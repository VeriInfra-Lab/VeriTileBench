import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidatePacking
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateReverseRotarySource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateOutputSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.RotaryAdjointRun
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateTail

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateTail

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (finite_keep)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine)
open local_mla_fa4_te_rope_thd_absorb_dx.RotaryCoefficients (FiniteCoefficients)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (preserved)

noncomputable section
set_option maxRecDepth 41900
set_option maxHeartbeats 17000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev chunk (offset count : Nat) := (body.drop offset).take count

private theorem finite_at {m : Renaming} {s : State Word} {old new : RegionName}
    (port : m.regions old = new) (data : FiniteMemory s old 8192) :
    FiniteMemory (relabel m s) new 8192 := by
  intro i live
  obtain ⟨value, cell, finite⟩ := data i live
  have atPort := relabel_mem m s old i
  rw [port] at atPort
  exact ⟨value, atPort.trans cell, finite⟩

private theorem zero_at {m : Renaming} {s : State Word} {old new : RegionName} {size : Nat}
    (port : m.regions old = new) (data : ZeroMemory s old size) : ZeroMemory (relabel m s) new size := by
  intro i live
  obtain ⟨sign, cell⟩ := data i live
  have atPort := relabel_mem m s old i
  rw [port] at atPort
  exact ⟨sign, atPort.trans cell⟩

attribute [local irreducible] Kernels.candidate relabel in
private theorem rotate (rest : Algebra Word) (s : State Word)
    (key : MemoryAs s "candidate_vsum_1" 8192 (fun _ => bf plus16))
    (query : MemoryAs s "candidate_vadd_15" 196608 (fun _ => bf plus16))
    (angles : FiniteCoefficients s) :
    ∃ t, Trace (machine rest) caps (chunk 745 75) s t ∧
      ZeroMemory t "candidate_vadd_18" 8192 ∧ ZeroMemory t "candidate_vcat_10" 196608 := by
  let n := CandidateReverseRotarySource.names
  have trig : FiniteCoefficients (relabel n.symm s) :=
    ⟨finite_at (m := n.symm) (by decide +kernel) angles.queryCos,
      finite_at (m := n.symm) (by decide +kernel) angles.querySin,
      finite_at (m := n.symm) (by decide +kernel) angles.keyCos,
      finite_at (m := n.symm) (by decide +kernel) angles.keySin⟩
  obtain ⟨t, ran, k, q⟩ := local_mla_fa4_te_rope_thd_absorb_dx.RotaryAdjointRun.execute rest
    (relabel n.symm s) (source_memory (names := n) (by decide +kernel) key)
    (source_memory (names := n) (by decide +kernel) query) trig
  exact ⟨relabel n t, CandidateReverseRotarySource.execute (machine rest) s t ran,
    zero_at (m := n) (by decide +kernel) k, zero_at (m := n) (by decide +kernel) q⟩

private theorem write_layout : CandidateOutputSource.slice CandidateOutputSource.donor 859 84 ++
    CandidateOutputSource.donor.drop 943 = CandidateOutputSource.slice CandidateOutputSource.donor 859 180 := rfl

private theorem write_tail : chunk 820 180 = body.drop 820 := rfl

attribute [local irreducible] Kernels.candidate relabel in
private theorem finish (rest : Algebra Word) (s : State Word) (saved : CandidateProjected.Saved s)
    (head : MemoryAs s "candidate_vselect_backward" 32768 (fun _ => bf plus16))
    (key : ZeroMemory s "candidate_vadd_18" 8192)
    (query : ZeroMemory s "candidate_vcat_10" 196608) :
    ∃ t, Trace (machine rest) caps (body.drop 820) s t ∧ t.mem "out" 0 = bf plus16 := by
  let n := CandidateOutputSource.names
  let initial := relabel n.symm s
  have saved' : local_mla_fa4_nonabsorb_varlen_dx.CandidateSaved.Data initial :=
    ⟨source_memory (names := n) (by decide +kernel) saved.qInput,
      source_memory (names := n) (by decide +kernel) saved.qNorm,
      source_memory (names := n) (by decide +kernel) saved.kInput,
      source_memory (names := n) (by decide +kernel) saved.kNorm,
      source_memory (names := n) (by decide +kernel) saved.qGain,
      source_memory (names := n) (by decide +kernel) saved.kGain,
      source_memory (names := n) (by decide +kernel) saved.qWeight,
      source_memory (names := n) (by decide +kernel) saved.qHeads,
      source_memory (names := n) (by decide +kernel) saved.kWeight⟩
  obtain ⟨a, keyRun, keyWord⟩ := local_mla_fa4_nonabsorb_varlen_dx.CandidateTail.key_gradient rest initial saved'
    (source_memory (names := n) (by decide +kernel) head)
    (zero_at (m := n.symm) (by decide +kernel) key)
  have q' : ZeroMemory initial "candidate_vcat_9" 196608 :=
    zero_at (m := n.symm) (by decide +kernel) query
  have keep_query : ZeroMemory a "candidate_vcat_9" 196608 := by
    intro i live
    obtain ⟨sign, word⟩ := q' i live
    exact ⟨sign, (preserved (machine rest) _ i _ (by decide +kernel) initial a keyRun.ran).trans word⟩
  obtain ⟨t, last, word⟩ := local_mla_fa4_nonabsorb_varlen_dx.CandidateTail.finish rest a
    (local_mla_fa4_nonabsorb_varlen_dx.CandidateSaved.carry keyRun (by decide +kernel) saved') keyWord keep_query
  have checked := CandidateOutputSource.execute (machine rest) s t (pin (keyRun.concat last) write_layout)
  have read := relabel_mem n t "out" 0
  rw [show n.regions "out" = "out" by decide +kernel] at read
  exact ⟨relabel n t, pin checked write_tail, read.trans word⟩

private theorem tail_layout : chunk 311 434 ++ (chunk 745 75 ++ body.drop 820) = body.drop 311 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (data : CandidateProjected.Result s)
    (qZero : ZeroMemory s "candidate_vadd_5" 65536) (kZero : ZeroMemory s "candidate_vadd_6" 8192)
    (coeff : FiniteCoefficients s) (grad : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) caps (body.drop 311) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, adjoint, sums, query, branch⟩ := CandidatePacking.execute rest s data qZero kZero grad
  have angles : FiniteCoefficients a :=
    ⟨finite_keep adjoint (by decide +kernel) coeff.queryCos,
      finite_keep adjoint (by decide +kernel) coeff.querySin,
      finite_keep adjoint (by decide +kernel) coeff.keyCos,
      finite_keep adjoint (by decide +kernel) coeff.keySin⟩
  obtain ⟨b, rotation, key, query⟩ := rotate rest a sums query angles
  have saved := CandidateProjected.keep_saved (adjoint.concat rotation) (by decide +kernel) data.saved
  obtain ⟨t, final, word⟩ := finish rest b saved (keep rotation (by decide +kernel) branch) key query
  exact ⟨t, pin (adjoint.concat (rotation.concat final)) tail_layout, word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateTail
