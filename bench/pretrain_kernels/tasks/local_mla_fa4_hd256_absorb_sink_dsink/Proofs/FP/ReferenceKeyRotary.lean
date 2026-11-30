import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceKey
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyRotary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferenceKeyRotary

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf witnessRest model)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd
open NormalizationWords (withKeyWidth)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open ReferenceKeySource (names)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
attribute [local irreducible] Transfers

private abbrev donor := local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody
private abbrev target := Kernels.original.surfaceBody
private abbrev former := ProjectionPrelude.bounds
private abbrev limits := WitnessInput.bounds
private abbrev block (code : List ComputeStmt) (offset length : Nat) := (code.drop offset).take length
private abbrev arithmetic (rest : Algebra Word) := model (witnessRest (withKeyWidth rest))

private theorem append {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

private theorem start_source :
    ProgramCorrespondence names (block donor 238 15) (block target 248 15) := by
  prove_reduction_correspondence

private theorem middle_source :
    ProgramCorrespondence names (block donor 253 10) (block target 263 10) := by
  prove_reduction_correspondence

private theorem end_source :
    ProgramCorrespondence names (block donor 263 10) (block target 273 10) := by
  prove_reduction_correspondence

private theorem donor_layout :
    block donor 238 15 ++ (block donor 253 10 ++ block donor 263 10) = block donor 238 35 := rfl

private theorem target_layout :
    block target 248 15 ++ (block target 263 10 ++ block target 273 10) = block target 248 35 := rfl

private theorem binding : ProgramCorrespondence names (block donor 238 35) (block target 248 35) := by
  rw [← donor_layout, ← target_layout]
  exact append start_source (append middle_source end_source)

private def ports : List RegionName :=
  ["vadd_5", "vcat_1", "vmm_2", "vmul_15", "vmul_16",
   "vmul_17", "vmul_18", "vsub_1"]

private theorem capacity (r : RegionName) (member : r ∈ ports) : former r = sourceBounds names limits r := by
  have matching : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp matching r member)

private theorem start_limits (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (block donor 238 15) := by prove_bound_transfer capacity
private theorem middle_limits (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (block donor 253 10) := by prove_bound_transfer capacity
private theorem end_limits (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (block donor 263 10) := by prove_bound_transfer capacity

private theorem limits_ok (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (block donor 238 35) := by
  rw [← donor_layout]
  exact VeriTile.Triton.FP.AbsorbCandidateBounds.append (start_limits M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (middle_limits M) (end_limits M))

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (latent : ReferenceKey.Latent s) :
    ∃ t, Trace (arithmetic rest) limits (block target 248 35) s t ∧
      MemoryAs t "vcat_1" 16384 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  have cells : ReferenceKey.Latent seed :=
    source_memory (names := names) (source := "vmm_2") (by decide +kernel) latent
  obtain ⟨t, ran, word, _⟩ := KeyRotary.original rest seed cells
  have safe := trace (arithmetic rest) former (sourceBounds names limits) _ (limits_ok _) seed ran.safe
  exact ⟨relabel names t, binding.transfer_trace (arithmetic rest) limits s t ran.ran safe,
    target_memory (names := names) (target := "vcat_1") (by decide +kernel) word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferenceKeyRotary
