import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardValueDots
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.LatentProducts
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_absorb_fwd.ProjectionPrelude (bounds write_frame bind_trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_dx.CandidateScores (backend argument)
noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 14000000
private abbrev body := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev M (rest : Algebra Word) := model (witnessRest (withKeyWidth rest))

private def Reads (rest : Algebra Word) (s : State Word) (source : List ComputeStmt)
    (port : RegionName) (width : Nat) (P : State Word → Prop) : Prop :=
  ∃ t, Trace (M rest) bounds source s t ∧ P t ∧ Frames [(port,width)] s t

private theorem bind {rest : Algebra Word} {code source : List ComputeStmt}
    {s : State Word} {r : RegionName} {size : Nat} {P : State Word → Prop}
    (known : Reads rest s code r size P) (sourceMatches : code = source) :
    Reads rest s source r size P := sourceMatches ▸ known


attribute [local irreducible] CandidateWiden53.evaluate in
private theorem step53 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vbmm" 1048576 (AbsorbedQuery.outputWord)) :
    Reads rest s ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 274).take 5) "candidate_vto_copy_22" 524288 (fun t => MemoryAs t "candidate_vto_copy_22" 524288 (LatentDot55.queryWordAt)) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := CandidateWiden53.evaluate primitive 524288 s
  have ran : Trace (M rest) bounds (CandidateWiden53.code 524288).surfaceBody s next.val :=
    ⟨next.property, CandidateWiden53.safe primitive 524288 s bounds (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have data : MemoryAs next.val "candidate_vto_copy_22" 524288 (LatentDot55.queryWordAt) :=
    CandidateWiden53.words primitive 524288 s (Nat.le_refl _) input0
  have frame : Frames [("candidate_vto_copy_22",524288)] s next.val :=
    write_frame (CandidateWiden53.frame primitive 524288 s)
  exact bind ⟨next.val,ran,data,frame⟩ CandidateWiden53.code_exact


attribute [local irreducible] CandidateWiden54.evaluate in
private theorem step54 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    Reads rest s ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 279).take 5) "candidate_vto_copy_23" 65536 (fun t => MemoryAs t "candidate_vto_copy_23" 65536 (fun _ => LatentDot55.latentWord)) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := CandidateWiden54.evaluate primitive 65536 s
  have ran : Trace (M rest) bounds (CandidateWiden54.code 65536).surfaceBody s next.val :=
    ⟨next.property, CandidateWiden54.safe primitive 65536 s bounds (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have data : MemoryAs next.val "candidate_vto_copy_23" 65536 (fun _ => LatentDot55.latentWord) :=
    CandidateWiden54.words primitive 65536 s (Nat.le_refl _) input0
  have frame : Frames [("candidate_vto_copy_23",65536)] s next.val :=
    write_frame (CandidateWiden54.frame primitive 65536 s)
  exact bind ⟨next.val,ran,data,frame⟩ CandidateWiden54.code_exact
theorem first (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vbmm" 1048576 AbsorbedQuery.outputWord)
    (key : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (backend rest) bounds ((body.drop 274).take 18) s t ∧
      MemoryAs t "candidate_vmm_3" 131072 (fun _ => fp scoreWord) := by
  let k := argument rest
  obtain ⟨a, q, qWords, _⟩ := step53 k s query
  obtain ⟨b, keys, kWords, _⟩ := step54 k a (keep q (by decide +kernel) key)
  obtain ⟨t, product, answer, _⟩ := LatentDot55.execute (witnessRest (withKeyWidth k)) bounds b
    (keep keys (by decide +kernel) qWords) kWords (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨t, pin (q.concat (keys.concat product)) (by rfl), answer⟩
#axiomsClean first
attribute [local irreducible] CandidateWiden68.evaluate in
private theorem step68_at (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vbmm" 1048576 (AbsorbedQuery.outputWord))
    (rows : Nat) (fit : rows ≤ 524288) (out : rows ≤ bounds "candidate_vto_copy_27") :
    ∃ t, Trace (M rest) bounds (CandidateWiden68.code rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_27" rows (LatentDot70.queryWordAt) ∧ Frames [("candidate_vto_copy_27",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := CandidateWiden68.evaluate primitive rows s
  have ran : Trace (M rest) bounds (CandidateWiden68.code rows).surfaceBody s next.val :=
    ⟨next.property, CandidateWiden68.safe primitive rows s bounds (by decide +kernel) fit out⟩
  exact ⟨next.val, ran, CandidateWiden68.words primitive rows s fit input, write_frame (CandidateWiden68.frame primitive rows s)⟩

private theorem step68 (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vbmm" 1048576 (AbsorbedQuery.outputWord)) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 357).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_27" 524288 (LatentDot70.queryWordAt) ∧ Frames [("candidate_vto_copy_27",524288)] s t := by
  obtain ⟨next, ran, data, frame⟩ := step68_at rest s input 524288 (Nat.le_refl _) (by decide +kernel)
  exact ⟨next, bind_trace ran CandidateWiden68.code_exact, data, frame⟩


attribute [local irreducible] CandidateWiden69.evaluate in
private theorem step69_at (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (rows : Nat) (fit : rows ≤ 65536) (out : rows ≤ bounds "candidate_vto_copy_28") :
    ∃ t, Trace (M rest) bounds (CandidateWiden69.code rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_28" rows (fun _ => LatentDot70.latentWord) ∧ Frames [("candidate_vto_copy_28",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := CandidateWiden69.evaluate primitive rows s
  have ran : Trace (M rest) bounds (CandidateWiden69.code rows).surfaceBody s next.val :=
    ⟨next.property, CandidateWiden69.safe primitive rows s bounds (by decide +kernel) fit out⟩
  exact ⟨next.val, ran, CandidateWiden69.words primitive rows s fit input, write_frame (CandidateWiden69.frame primitive rows s)⟩

private theorem step69 (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 362).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_28" 65536 (fun _ => LatentDot70.latentWord) ∧ Frames [("candidate_vto_copy_28",65536)] s t := by
  obtain ⟨next, ran, data, frame⟩ := step69_at rest s input 65536 (Nat.le_refl _) (by decide +kernel)
  exact ⟨next, bind_trace ran CandidateWiden69.code_exact, data, frame⟩
theorem second (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vbmm" 1048576 AbsorbedQuery.outputWord)
    (key : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (backend rest) bounds ((body.drop 357).take 18) s t ∧
      MemoryAs t "candidate_vmm_5" 131072 (fun _ => fp scoreWord) := by
  let k := argument rest
  obtain ⟨a, q, qWords, _⟩ := step68 k s query
  obtain ⟨b, keys, kWords, _⟩ := step69 k a (keep q (by decide +kernel) key)
  obtain ⟨t, product, answer, _⟩ := LatentDot70.execute (witnessRest (withKeyWidth k)) bounds b
    (keep keys (by decide +kernel) qWords) kWords (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨t, pin (q.concat (keys.concat product)) (by rfl), answer⟩
#axiomsClean second
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.LatentProducts
