import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceAnglesSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceMaskSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceKeyCastSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceCastWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.AngleFrequency
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferencePosition
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.ReferenceMaskTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.ReferencePositionAndMask

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf oldCausalWord keyWord)
open VeriTile.Triton.FP.PermutePair (plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend cosine sine)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (preserved)

noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 2400000

private abbrev body := Kernels.original.surfaceBody
private abbrev bounds := BufferBounds.bounds
private abbrev chunk (code : List ComputeStmt) (start count : Nat) := (code.drop start).take count
private abbrev narrow (word : FP.Value .fp32) := FP.cast .bf16 .ieeeValue word

structure Prepared (s : State Word) : Prop where
  cosines : MemoryAs s "vto_copy_14" 32 (fun _ => bf (narrow (cosine zero32)))
  sines : MemoryAs s "vto_copy_15" 32 (fun _ => bf (narrow (sine zero32)))
  mask : MemoryAs s "vwhere" 128 (fun i => bf (oldCausalWord i))
  keyHeads : MemoryAs s "vto_copy_18" 524288 (fun i =>
    bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16))

private theorem joined {M : Algebra Word} {caps : RegionName → Nat} {code : List ComputeStmt}
    {s a t : State Word} (offset len tail : Nat)
    (first : Trace M caps (chunk code offset len) s a)
    (last : Trace M caps (chunk code (offset + len) tail) a t) :
    Trace M caps (chunk code offset (len + tail)) s t :=
  pin (first.concat last) (by simp only [chunk, ← List.drop_drop, ← List.take_add])

private theorem position_source :
    (local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.code 128).surfaceBody =
      chunk ReferenceAnglesSource.donor 80 4 := rfl

attribute [local irreducible] Kernels.original relabel in
theorem rotate (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) bounds (chunk body 75 64) s t ∧
      MemoryAs t "vto_copy_14" 32 (fun _ => bf (narrow (cosine zero32))) ∧
      MemoryAs t "vto_copy_15" 32 (fun _ => bf (narrow (sine zero32))) := by
  let M := backend rest
  let n := ReferenceAnglesSource.names
  let view := relabel n.symm s
  let pos := local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.evaluate M 128 view
  have positions : Trace M ReferenceAnglesSource.former (chunk ReferenceAnglesSource.donor 80 4) view pos.val :=
    pin ⟨pos.property, local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.safe M 128 view
      ReferenceAnglesSource.former (by decide +kernel)⟩ position_source
  obtain ⟨b, frequency, angles⟩ := local_mla_fa4_absorb_varlen_fwd.AngleFrequency.reference rest pos.val
  have origin := local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.first M 128 view (by decide)
  have position := (preserved M "vcat" 0 _ (by decide +kernel) _ _ frequency.ran).trans origin
  obtain ⟨t, trig, cosines, sines⟩ := local_mla_fa4_absorb_varlen_fwd.ReferenceTrigonometry.execute rest b position angles
  have raw : Trace M ReferenceAnglesSource.former (chunk ReferenceAnglesSource.donor 80 64) view t :=
    joined 80 4 60 positions (joined 84 25 35 frequency trig)
  exact ⟨relabel n t, ReferenceAnglesSource.execute M s t raw,
    target_memory (names := n) rfl cosines, target_memory (names := n) rfl sines⟩

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (key : ReferenceCastWords.rawKeys s) :
    ∃ t, Trace (backend rest) bounds (chunk body 75 107) s t ∧ Prepared t := by
  let M := backend rest
  let m := ReferenceMaskSource.names
  let n := ReferenceKeyCastSource.names
  obtain ⟨a, rotation, cosines, sines⟩ := rotate rest s
  obtain ⟨b, guard, mask⟩ := local_mla_fa4_nonabsorb_varlen_fwd.ReferenceMaskTransfer.execute rest (relabel m.symm a)
  have guarded := ReferenceMaskSource.Slice.execute M a b guard
  have beforeKey : Trace M bounds (chunk body 75 102) s (relabel m b) := joined 75 64 38 rotation guarded
  have k := keep beforeKey (by decide +kernel) key
  obtain ⟨c, late, words⟩ := ReferenceCastWords.key_cast rest (relabel n.symm (relabel m b))
    (source_memory (names := n) rfl k)
  have keyRun := ReferenceKeyCastSource.Slice.execute M (relabel m b) c late
  have after := guarded.concat keyRun
  have maskReady : MemoryAs (relabel m b) "vwhere" 128 (fun i => bf (oldCausalWord i)) :=
    target_memory (names := m) rfl mask
  have port : n.regions "vto_copy_5" = "vto_copy_18" := by decide +kernel
  exact ⟨relabel n c, joined 75 102 5 beforeKey keyRun,
    ⟨keep after (by decide +kernel) cosines, keep after (by decide +kernel) sines,
      keep keyRun (by decide +kernel) maskReady, target_memory (names := n) port words⟩⟩

#axiomsClean rotate
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.ReferencePositionAndMask
