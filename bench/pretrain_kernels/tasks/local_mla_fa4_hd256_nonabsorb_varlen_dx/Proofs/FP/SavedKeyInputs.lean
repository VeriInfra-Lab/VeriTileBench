import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateTail
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.SavedKeyInputs

open local_mla_fa4_nonabsorb_varlen_dx
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine profile)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (finite_keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_varlen_dx.CandidateReverseCommon (body bounds chunk)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 23500000

abbrev segmentConfiguration (rest : Algebra Word) := withLog (profile rest)

private theorem add_and_log (rest : Algebra Word) :
    withBf16Add (withLog (withBf16Add rest)) = withLog (withBf16Add rest) := by
  unfold withBf16Add withLog
  congr 1
  funext precision dtype op lhs rhs
  cases dtype <;> cases op <;> rfl

theorem same_machine (rest : Algebra Word) :
    local_mla_fa4_nonabsorb_varlen_wgrad.CandidateActivation.machine (segmentConfiguration rest) = machine rest := by
  apply congrArg backend
  exact add_and_log _

private theorem adjacent (start count more : Nat) :
    chunk start count ++ chunk (start + count) more = chunk start (count + more) := by
  simp only [chunk, ← List.drop_drop, ← List.take_add]

private theorem stitch {M : Algebra Word} {s a t : State Word} (start count more : Nat)
    (head : Trace M bounds (chunk start count) s a) (tail : Trace M bounds (chunk (start + count) more) a t) :
    Trace M bounds (chunk start (count + more)) s t :=
  pin (head.concat tail) (adjacent start count more)

private theorem zero {s : State Word} {port : RegionName} {size : Nat}
    (read : MemoryAs s port size (fun _ => bf plus16)) : ZeroMemory s port size :=
  fun i live => ⟨Bool.false, read i live⟩

private theorem moved_zero {m : Renaming} {s : State Word} {old new : RegionName} {size : Nat}
    (map : m.regions old = new) (read : ZeroMemory s old size) : ZeroMemory (relabel m s) new size := by
  intro i live
  obtain ⟨sign, cell⟩ := read i live
  have same := relabel_mem m s old i
  rw [map] at same
  exact ⟨sign, same.trans cell⟩

private theorem moved_finite {m : Renaming} {s : State Word} {old new : RegionName}
    (map : m.regions old = new) (read : FiniteMemory s old 8192) : FiniteMemory (relabel m s) new 8192 := by
  intro i live
  obtain ⟨word, cell, data⟩ := read i live
  have same := relabel_mem m s old i
  rw [map] at same
  exact ⟨word, same.trans cell, data⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word)
    (kInput : MemoryAs s "candidate_vto_copy_20" 32768 (fun _ => VeriTile.Triton.FP.NonAbsorbWideScore.fp VeriTile.Triton.FP.NonAbsorbWideScore.sixteen32))
    (kNorm : MemoryAs s "candidate_vrsqrt_1" 128 (fun _ => VeriTile.Triton.FP.NonAbsorbWideScore.fp VeriTile.Triton.FP.NonAbsorbWideScore.inverse16))
    (kGain : MemoryAs s "candidate_vto_copy_4" 256 (fun _ => bf VeriTile.Triton.FP.NonAbsorbWideScore.one16))
    (kWeight : MemoryAs s "candidate_vto_copy_3" 163840 (fun i => bf (if i / 512 < 256 ∧ i % 512 = 0 then VeriTile.Triton.FP.NonAbsorbWideScore.sixteen16 else plus16)))
    (latent : MemoryAs s "candidate_vselect_backward" 32768 (fun _ => bf plus16))
    (rope : ZeroMemory s "candidate_vadd_20" 8192) :
    ∃ t, Trace (machine rest) bounds (chunk 859 84) s t ∧
      MemoryAs t "candidate_vmm_5" 65536 (fun _ => bf plus16) := by
  let n := CandidateKeyRmsSource.names
  have inputs : CandidateTailDonor.RmsInputs (relabel n.symm s) :=
    ⟨source_memory (names := n) (by decide +kernel) kInput,
      source_memory (names := n) (by decide +kernel) kNorm,
      source_memory (names := n) (by decide +kernel) kGain⟩
  obtain ⟨a, rms, coeff⟩ := CandidateTailDonor.rms rest (relabel n.symm s) inputs
    (source_memory (names := n) (by decide +kernel) latent)
  let b := relabel n a
  have step859 := CandidateKeyRmsSource.execute (machine rest) s a rms
  have weights := target_memory (names := n)
    (by decide +kernel : n.regions "candidate_vto_copy_73" = "candidate_vto_copy_41") coeff
  have retained : ZeroMemory b "candidate_vadd_20" 8192 := by
    intro i live
    obtain ⟨sign, cell⟩ := rope i live
    exact ⟨sign, (preserved (machine rest) _ i _ (by decide +kernel) s b step859.ran).trans cell⟩
  obtain ⟨c, step930, joined⟩ := RotaryAdjoint.PackKey.execute rest b (zero weights) retained
  have until935 := stitch 859 71 5 step859 step930
  obtain ⟨t, step935, gradient⟩ := AdjointMatrix.InputFromKey.execute rest c joined
    (keep until935 (by decide +kernel) kWeight)
  exact ⟨t, stitch 859 76 8 until935 step935, gradient⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.SavedKeyInputs
