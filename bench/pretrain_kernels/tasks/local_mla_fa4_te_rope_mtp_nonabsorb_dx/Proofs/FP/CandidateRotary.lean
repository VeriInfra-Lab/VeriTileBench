import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_nonabsorb_dx.Proofs.FP.CandidateRotaryDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_nonabsorb_dx.Proofs.FP.CandidateRotarySource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.RotaryCoefficients

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_nonabsorb_dx.CandidateRotary

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_te_rope_thd_absorb_dx.RotaryCoefficients (FiniteCoefficients)

noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 9000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds

private theorem zero_at {n : Renaming} {s : State Word} {old new : RegionName} {length : Nat}
    (port : n.regions old = new) (input : ZeroMemory s old length) :
    ZeroMemory (relabel n s) new length := by
  intro i live
  obtain ⟨sign, cell⟩ := input i live
  have read := relabel_mem n s old i
  rw [port] at read
  exact ⟨sign, read.trans cell⟩

private theorem finite_at {n : Renaming} {s : State Word} {old new : RegionName}
    (port : n.regions old = new) (input : FiniteMemory s old 8192) :
    FiniteMemory (relabel n s) new 8192 := by
  intro i live
  obtain ⟨value, cell, finite⟩ := input i live
  have read := relabel_mem n s old i
  rw [port] at read
  exact ⟨value, read.trans cell, finite⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (key : MemoryAs s "candidate_vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256))))) :
    ∃ t, Trace (backend rest) caps ((body.drop 186).take 125) s t ∧
      ZeroMemory t "candidate_vadd_5" 65536 ∧ ZeroMemory t "candidate_vadd_6" 8192 ∧
      FiniteCoefficients t := by
  let n := CandidateRotarySource.names
  obtain ⟨t, ran, qZero, kZero, trig⟩ := CandidateRotaryDonor.execute rest (relabel n.symm s)
    (source_memory (names := n) (by decide +kernel) query)
    (source_memory (names := n) (by decide +kernel) key)
  exact ⟨relabel n t, CandidateRotarySource.execute (backend rest) s t ran,
    zero_at (n := n) (by decide +kernel) qZero, zero_at (n := n) (by decide +kernel) kZero,
    ⟨finite_at (n := n) (by decide +kernel) trig.queryCos,
      finite_at (n := n) (by decide +kernel) trig.querySin,
      finite_at (n := n) (by decide +kernel) trig.keyCos,
      finite_at (n := n) (by decide +kernel) trig.keySin⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_nonabsorb_dx.CandidateRotary
