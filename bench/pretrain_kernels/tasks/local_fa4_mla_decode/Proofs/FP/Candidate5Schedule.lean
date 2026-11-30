import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate5Flow
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.ScoreProducts

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame GroupFrame first_cell_after_grouped frame_after_grouped)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 13000000

attribute [local irreducible] prepareCandidate5 in
theorem execute_candidate5_grouped (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (query : CandidateQueryZeros s) (key : CandidateKeyZeros s) :
    ∃ t, Trace (model rest) b candidate5.surfaceBody s t ∧ MatrixFrame "candidate_vbmm_1" s t ∧ (∀ j : Fin 256, t.mem "candidate_vbmm_1" j.val=f32Cell zero32) := by
  let start := prepareCandidate5 rest 256 512 s
  have init : Trace (model rest) b (startCandidate5 256 512) s start.val :=
    ⟨start.property,safePrepareCandidate5 rest 256 512 s b⟩
  have mem : start.val.mem=s.mem := by unfold start prepareCandidate5; rfl
  have frame : MatrixFrame "candidate_vbmm_1" s start.val := fun r x _ => congrFun (congrFun mem r) x
  have each (g : Nat) (u : State Word) (inside : g<8) (axes : AxesCandidate5 256 512 u) :
      ∃ t, Trace (model rest) b (bodyCandidate5 256 512) (u.setReg "r5_group" .nat [] (fun _=>g)) t ∧ AxesCandidate5 256 512 t ∧
        GroupFrame "candidate_vbmm_1" 256 g u t ∧ (g=0 → MatrixFrame "candidate_vbmm_1" s u → (∀ j : Fin 256, t.mem "candidate_vbmm_1" j.val=f32Cell zero32)) := by
    obtain ⟨t,ran⟩ := candidate_dot_step5 rest b 256 512 u g axes (by decide) inside
      (fit "candidate_vto_copy_2" 4096 (by decide))
      (fit "candidate_vto_copy_3" 131072 (by decide))
      (fit "candidate_vbmm_1" 2048 (by decide))
    refine ⟨t,ran.trace,ran.axes,ran.frame,?_⟩
    intro first prior j
    subst g
    have seen := ran.output ((0:Fin 1),j,PUnit.unit)
    simp only [dotAddress5,Nat.zero_mul,Nat.zero_add,Fin.val_zero] at seen
    have q : CandidateQueryZeros u := by intro i hi; rw [prior "candidate_vto_copy_2" i (by decide)]; exact query i hi
    have k : CandidateKeyZeros u := by intro i hi; rw [prior "candidate_vto_copy_3" i (by decide)]; exact key i hi
    exact seen.trans (candidate_zero_score_row rest u q k j)
  obtain ⟨t,tail,kept,seen⟩ := first_row_after_grouped (model rest) b "r5_group" 8 256
    (by decide) 256 (by decide) (bodyCandidate5 256 512) "candidate_vbmm_1" (f32Cell zero32) (AxesCandidate5 256 512)
    s start.val (preparedCandidate5 rest 256 512 s) frame each
  refine ⟨t,?_,kept,seen⟩
  rw [←widthCandidate5_exact,splitCandidate5]
  exact init.concat tail

#axiomsClean execute_candidate5_grouped
end
end VeriTile.Triton.FP.FA4MLA.Decode
