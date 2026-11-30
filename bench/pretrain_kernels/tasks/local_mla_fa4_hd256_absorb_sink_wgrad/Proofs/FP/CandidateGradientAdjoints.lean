import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateAdjointTileWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientAdjoints

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 1800000

inductive Stage
  | firstKey | firstValue | secondKey | secondValue

def offset : Stage → Nat
  | .firstKey => 542
  | .firstValue => 556
  | .secondKey => 651
  | .secondValue => 665

def leftInput : Stage → RegionName
  | .firstKey => "candidate_vmul_26"
  | .firstValue => "candidate_vexp"
  | .secondKey => "candidate_vmul_32"
  | .secondValue => "candidate_vexp_2"

def rightInput : Stage → RegionName
  | .firstKey => "candidate_vto_copy_43"
  | .firstValue => "candidate_vto_copy_46"
  | .secondKey => "candidate_vto_copy_52"
  | .secondValue => "candidate_vto_copy_55"

def output : Stage → RegionName
  | .firstKey => "candidate_vbmm_13"
  | .firstValue => "candidate_vbmm_14"
  | .secondKey => "candidate_vbmm_18"
  | .secondValue => "candidate_vbmm_19"

private def registerSwaps : Stage → List (RegName × RegName)
  | .firstKey => []
  | .firstValue => [("r104_col", "r107_col"),
      ("r104_group", "r107_group"),
      ("r104_lane", "r107_lane"),
      ("r104_left", "r107_left"),
      ("r104_right", "r107_right"),
      ("r104_row", "r107_row"),
      ("r104_value", "r107_value")]
  | .secondKey => [("r104_col", "r127_col"),
      ("r104_group", "r127_group"),
      ("r104_lane", "r127_lane"),
      ("r104_left", "r127_left"),
      ("r104_right", "r127_right"),
      ("r104_row", "r127_row"),
      ("r104_value", "r127_value")]
  | .secondValue => [("r104_col", "r130_col"),
      ("r104_group", "r130_group"),
      ("r104_lane", "r130_lane"),
      ("r104_left", "r130_left"),
      ("r104_right", "r130_right"),
      ("r104_row", "r130_row"),
      ("r104_value", "r130_value")]

private def regionSwaps : Stage → List (RegionName × RegionName)
  | .firstKey => []
  | .firstValue => [("candidate_vbmm_13", "candidate_vbmm_14"),
      ("candidate_vmul_26", "candidate_vexp"),
      ("candidate_vto_copy_43", "candidate_vto_copy_46")]
  | .secondKey => [("candidate_vbmm_13", "candidate_vbmm_18"),
      ("candidate_vmul_26", "candidate_vmul_32"),
      ("candidate_vto_copy_43", "candidate_vto_copy_52")]
  | .secondValue => [("candidate_vbmm_13", "candidate_vbmm_19"),
      ("candidate_vmul_26", "candidate_vexp_2"),
      ("candidate_vto_copy_43", "candidate_vto_copy_55")]

private def names (stage : Stage) : Renaming :=
  ⟨(registerSwaps stage).foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    (regionSwaps stage).foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private theorem left_name (stage : Stage) : (names stage).regions "candidate_vmul_26" = leftInput stage := by
  cases stage <;> decide +kernel

private theorem right_name (stage : Stage) : (names stage).regions "candidate_vto_copy_43" = rightInput stage := by
  cases stage <;> decide +kernel

private theorem output_name (stage : Stage) : (names stage).regions "candidate_vbmm_13" = output stage := by
  cases stage <;> decide +kernel

private abbrev candidate := Kernels.candidate.surfaceBody

private theorem binding (stage : Stage) :
    ProgramCorrespondence (names stage) ((candidate.drop 542).take 4) ((candidate.drop (offset stage)).take 4) := by
  cases stage <;> prove_reduction_correspondence

private abbrev limits := WitnessInput.bounds

abbrev Words (s : State Word) (r : RegionName) (count : Nat) :=
  MemoryAs s r count (fun _ => fp zero32)

abbrev Products (stage : Stage) (s : State Word) :=
  ∀ i j : Nat, i < 131072 → j < 262144 →
    FP.mul .ieeeValue ((s.mem (leftInput stage) i).read .real).f32
      ((s.mem (rightInput stage) j).read .real).f32 = zero32

private theorem source_products (stage : Stage) (s : State Word) (products : Products stage s) :
    CandidateAdjointTileWords.Products (relabel (names stage).symm s) := by
  intro i j a b
  change FP.mul .ieeeValue ((s.mem ((names stage).regions "candidate_vmul_26") i).read .real).f32
    ((s.mem ((names stage).regions "candidate_vto_copy_43") j).read .real).f32 = zero32
  rw [left_name, right_name]
  exact products i j a b

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (stage : Stage) (s : State Word) (products : Products stage s) :
    ∃ t, Trace (backend rest) limits ((candidate.drop (offset stage)).take 4) s t ∧
      Words t (output stage) 262144 := by
  let seed := relabel (names stage).symm s
  let caps := sourceBounds (names stage) limits
  obtain ⟨t, ran, words⟩ := CandidateAdjointTileWords.execute rest caps seed
    (source_products stage s products) (by cases stage <;> decide +kernel)
    (by cases stage <;> decide +kernel) (by cases stage <;> decide +kernel)
  have checked : Trace (backend rest) caps ((candidate.drop 542).take 4) seed t :=
    pin ran CandidateAdjointTile.source
  exact ⟨relabel (names stage) t, (binding stage).transfer_trace (backend rest) limits s t checked.ran checked.safe,
    target_memory (names := names stage) (target := output stage) (output_name stage) words⟩

theorem key_products (stage : Stage) (s : State Word)
    (delta : Words s (leftInput stage) 131072)
    (query : MemoryAs s (rightInput stage) 262144 (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0))))) :
    Products stage s := by
  intro i j hi hj
  rw [delta i hi, query j hj]
  simp only [read_fp]
  exact ZeroDot.zero_mul_head _ _

theorem value_products (stage : Stage) (s : State Word) (active : Nat → Bool)
    (weights : MemoryAs s (leftInput stage) 131072 (fun i => fp (if active i then one32 else zero32)))
    (gradient : Words s (rightInput stage) 262144) : Products stage s := by
  intro i j hi hj
  rw [weights i hi, gradient j hj]
  simp only [read_fp]
  exact ZeroDot.weight_mul_zero _

#axiomsClean execute
#axiomsClean key_products
#axiomsClean value_products
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientAdjoints
