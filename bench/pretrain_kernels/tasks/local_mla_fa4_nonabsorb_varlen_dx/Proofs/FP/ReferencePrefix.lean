import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceProjectionSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceGuardSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceAttentionSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceAdjointSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.ReferencePrefix

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp oldCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs Prepared)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend cosine sine cosine_finite sine_finite)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 43000
set_option maxHeartbeats 12500000

private abbrev body := Kernels.original.surfaceBody
private abbrev limits := BufferBounds.bounds
private abbrev chunk (source : List ComputeStmt) (start count : Nat) := (source.drop start).take count
private abbrev narrow (x : FP.Value .fp32) := FP.cast .bf16 .ieeeValue x
private theorem adjacent (source : List ComputeStmt) (offset count extra : Nat) :
    chunk source offset count ++ chunk source (offset + count) extra =
      chunk source offset (count + extra) := by
  simp only [chunk, ← List.drop_drop, ← List.take_add]

private theorem source_inputs {s : State Word} (data : Inputs s) :
    Inputs (relabel ReferenceProjectionSource.names.symm s) :=
  ⟨source_memory (by decide +kernel) data.input,
    source_memory (by decide +kernel) data.queryProjection,
    source_memory (by decide +kernel) data.queryGain,
    source_memory (by decide +kernel) data.queryHeads,
    source_memory (by decide +kernel) data.keyProjection,
    source_memory (by decide +kernel) data.keyGain,
    source_memory (by decide +kernel) data.keyHeads,
    source_memory (by decide +kernel) data.outputWeight⟩

attribute [local irreducible] Kernels.original relabel in
theorem project (rest : Algebra Word) (s : State Word) (data : Inputs s) :
    ∃ t, Trace (backend rest) limits (body.take 80) s t ∧ Prepared "" t := by
  let n := ReferenceProjectionSource.names
  let donor := ReferenceProjectionSource.donor
  obtain ⟨a, b, front, middle, typed⟩ :=
    local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceCastWords.prepare rest (relabel n.symm s) (source_inputs data)
  obtain ⟨c, key, cells⟩ := local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceCastWords.key_cast rest b typed.keyHeads
  obtain ⟨t, output, out⟩ :=
    local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceCastWords.output_cast rest c (keep key (by decide +kernel) typed.output)
  have first := pin (front.concat middle) (adjacent donor 0 50 20)
  have through := pin (first.concat (pin (key.concat output) (adjacent donor 70 5 5))) (adjacent donor 0 70 10)
  have ran := ReferenceProjectionSource.execute (backend rest) s t through
  have latter := key.concat output
  have result : Prepared "" (relabel n t) :=
    ⟨target_memory (names := n) (by decide +kernel) (keep latter (by decide +kernel) typed.input),
      target_memory (names := n) (by decide +kernel) (keep latter (by decide +kernel) typed.queryProjection),
      target_memory (names := n) (by decide +kernel) (keep latter (by decide +kernel) typed.queryGain),
      target_memory (names := n) (by decide +kernel) (keep latter (by decide +kernel) typed.queryHeads),
      target_memory (names := n) (by decide +kernel) (keep latter (by decide +kernel) typed.keyProjection),
      target_memory (names := n) (by decide +kernel) (keep latter (by decide +kernel) typed.keyGain),
      target_memory (names := n) (by decide +kernel) (keep output (by decide +kernel) cells),
      target_memory (names := n) (by decide +kernel) out⟩
  exact ⟨relabel n t, ran, result⟩

attribute [local irreducible] Kernels.original relabel in
theorem guard (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) limits (chunk body 80 102) s t ∧
      MemoryAs t "vto_copy_14" 32 (fun _ => bf (narrow (cosine zero32))) ∧
      MemoryAs t "vto_copy_15" 32 (fun _ => bf (narrow (sine zero32))) ∧
      MemoryAs t "vwhere" 128 (fun i => bf (oldCausalWord i)) := by
  let n := ReferenceGuardSource.names
  let m := local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceMaskSource.names
  obtain ⟨a, angles, cosines, sines⟩ :=
    local_mla_fa4_nonabsorb_varlen_wgrad.ReferencePositionAndMask.rotate rest (relabel n.symm s)
  obtain ⟨b, mask, words⟩ :=
    local_mla_fa4_nonabsorb_varlen_fwd.ReferenceMaskTransfer.execute rest (relabel m.symm a)
  have guarded := local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceMaskSource.Slice.execute (backend rest) a b mask
  have through := pin (angles.concat guarded) (adjacent ReferenceGuardSource.donor 75 64 38)
  have observed : MemoryAs (relabel m b) "vwhere" 128 (fun i => bf (oldCausalWord i)) :=
    target_memory (names := m) (by decide +kernel) words
  exact ⟨relabel n (relabel m b), ReferenceGuardSource.execute (backend rest) s (relabel m b) through,
    target_memory (names := n) (by decide +kernel) (keep guarded (by decide +kernel) cosines),
    target_memory (names := n) (by decide +kernel) (keep guarded (by decide +kernel) sines),
    target_memory (names := n) (by decide +kernel) observed⟩

private theorem prepare_at {t : State Word} (data : Prepared "" t) :
    Prepared "" (relabel local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceAttentionSource.names.symm
      (relabel ReferenceAttentionSource.names.symm t)) := by
  let n := ReferenceAttentionSource.names
  let v := local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceAttentionSource.names
  have carried {src mid dst : RegionName} {len : Nat} {words : Nat → Cell Word}
      (an : n.regions mid = dst) (bv : v.regions src = mid)
      (field : MemoryAs t dst len words) :
      MemoryAs (relabel v.symm (relabel n.symm t)) src len words :=
    source_memory (names := v) bv (source_memory (names := n) an field)
  exact ⟨carried (mid := "input0") (by decide +kernel) (by decide +kernel) data.input,
    carried (mid := "vto_copy") (by decide +kernel) (by decide +kernel) data.queryProjection,
    carried (mid := "vto_copy_1") (by decide +kernel) (by decide +kernel) data.queryGain,
    carried (mid := "vto_copy_2") (by decide +kernel) (by decide +kernel) data.queryHeads,
    carried (mid := "vto_copy_3") (by decide +kernel) (by decide +kernel) data.keyProjection,
    carried (mid := "vto_copy_4") (by decide +kernel) (by decide +kernel) data.keyGain,
    carried (by decide +kernel : n.regions "vto_copy_18" = "vto_copy_5")
      (by decide +kernel) data.keyHeads,
    carried (mid := "vto_copy_6") (by decide +kernel) (by decide +kernel) data.outputWeight⟩

attribute [local irreducible] Kernels.original relabel in
theorem after_guard (rest : Algebra Word) (s : State Word) (data : Prepared "" s)
    (cosWord sinWord : Nat → FP.Value .bf16)
    (cosines : MemoryAs s "vto_copy_14" 32 (fun i => bf (cosWord i)))
    (sines : MemoryAs s "vto_copy_15" 32 (fun i => bf (sinWord i)))
    (cosFinite : ∀ i < 32, ∃ sign magnitude, (cosWord i).decode = .finite sign magnitude)
    (sinFinite : ∀ i < 32, ∃ sign magnitude, (sinWord i).decode = .finite sign magnitude)
    (mask : MemoryAs s "vwhere" 128 (fun i => bf (oldCausalWord i))) :
    ∃ t, Trace (backend rest) limits (chunk body 182 274) s t ∧
      t.mem "vbmm_4" 0 = bf (FP.Value.qNaN .bf16) := by
  let M := backend rest
  let n := ReferenceAttentionSource.names
  let p := ReferenceAdjointSource.names
  let stage := relabel n.symm s
  obtain ⟨c, attention, nan⟩ := local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceExecution.attention rest stage
    (prepare_at data) cosWord sinWord
    (source_memory (names := n) (by decide +kernel) cosines)
    (source_memory (names := n) (by decide +kernel) sines)
    cosFinite sinFinite
    (source_memory (names := n) (by decide +kernel) mask)
  have throughAttention := ReferenceAttentionSource.execute M s c attention
  let afterAttention := relabel n c
  have nanAt : (relabel p.symm afterAttention).mem "vsoftmax" 0 = fp nan32 := by
    have atAdjoint := relabel_mem p.symm afterAttention "vsoftmax" 0
    have atScore := relabel_mem n c "vsoftmax" 0
    rw [show p.symm.regions "vsoftmax" = "vsoftmax" by decide +kernel] at atAdjoint
    rw [show n.regions "vsoftmax" = "vsoftmax" by decide +kernel] at atScore
    exact atAdjoint.trans (atScore.trans nan)
  let j := local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceAdjointSource.names
  let back := relabel p.symm afterAttention
  have nanSource : (relabel j.symm back).mem "vsoftmax" 0 = fp nan32 := by
    have atSource := relabel_mem j.symm back "vsoftmax" 0
    rw [show j.symm.regions "vsoftmax" = "vsoftmax" by decide +kernel] at atSource
    exact atSource.trans nanAt
  obtain ⟨d, adjoint, word⟩ :=
    local_mla_fa4_absorb_varlen_wgrad.ReferenceAttentionAdjoint.execute rest (relabel j.symm back) nanSource
  have joined := local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceAdjointSource.Part1.execute M back d adjoint
  have final := ReferenceAdjointSource.execute M afterAttention (relabel j d) joined
  refine ⟨relabel p (relabel j d),
    pin (throughAttention.concat final) (adjacent body 182 229 45), ?_⟩
  have actualWord := relabel_mem p (relabel j d) "vbmm_4" 0
  have donorWord := relabel_mem j d "vbmm_4" 0
  rw [show p.regions "vbmm_4" = "vbmm_4" by decide +kernel] at actualWord
  rw [show j.regions "vbmm_4" = "vbmm_4" by decide +kernel] at donorWord
  exact actualWord.trans (donorWord.trans word)

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits (body.take 456) s t ∧
      t.mem "vbmm_4" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨a, projected, data⟩ := project rest s input
  obtain ⟨b, geometry, cosines, sines, mask⟩ := guard rest a
  have ready : Prepared "" b :=
    ⟨keep geometry (by decide +kernel) data.input, keep geometry (by decide +kernel) data.queryProjection,
      keep geometry (by decide +kernel) data.queryGain, keep geometry (by decide +kernel) data.queryHeads,
      keep geometry (by decide +kernel) data.keyProjection, keep geometry (by decide +kernel) data.keyGain,
      keep geometry (by decide +kernel) data.keyHeads, keep geometry (by decide +kernel) data.outputWeight⟩
  obtain ⟨t, score, nan⟩ := after_guard rest b ready
    (fun _ => narrow (cosine zero32)) (fun _ => narrow (sine zero32)) cosines sines
    (fun _ _ => cosine_finite (q := 0) (by decide +kernel))
    (fun _ _ => sine_finite (q := 0) (by decide +kernel)) mask
  have through := concatenate_prefix (body := body) (offset := 80) (count := 102) projected geometry
  exact ⟨t, concatenate_prefix (body := body) (offset := 182) (count := 274) through score, nan⟩

#axiomsClean after_guard
#axiomsClean project
#axiomsClean guard
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.ReferencePrefix
