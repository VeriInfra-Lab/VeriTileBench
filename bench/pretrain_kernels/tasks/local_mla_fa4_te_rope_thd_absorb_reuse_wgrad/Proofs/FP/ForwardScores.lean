import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.RotaryQueryPack
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardRotaryScore
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardLatentScore
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.ForwardScores

open local_mla_fa4_absorb_reuse_varlen_dx
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp scoreWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment width)
open local_mla_fa4_absorb_reuse_varlen_dx.ForwardRotaryScore (area size)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 17500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := local_mla_fa4_absorb_reuse_varlen_dx.BufferBounds.bounds
private abbrev body := local_mla_fa4_absorb_reuse_varlen_dx.Kernels.candidate.surfaceBody

def target : Segment → RegionName
  | .first => "candidate_vadd_6"
  | .middle => "candidate_vadd_8"
  | .last => "candidate_vadd_10"

private def stem : Segment → String
  | .first => "r69"
  | .middle => "r85"
  | .last => "r101"

private def entries (seg : Segment) : List (RegName × RegName) :=
  match seg with
  | .first => []
  | .middle | .last => ["_z", "_value"].flatMap fun s =>
    [("r69" ++ s, stem seg ++ s), (stem seg ++ s, "r69" ++ s)]

private def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (entries seg)
    (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
    (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel), Equiv.refl _⟩

private def code (seg : Segment) (rows : Nat) : ComputeKernel :=
  let rotary := ForwardRotaryScore.target seg
  let latent := ForwardLatentScore.target seg
  let out := target seg
  let span := width seg
  let block := area seg
  triton {
    r69_z = tl.arange($(rows))
    r69_value = (tl.load($(rotary) + ((((r69_z / $(block)) % $(8)) * $(block)) + (((r69_z / $(span)) % $(span)) * $(span)) + (r69_z % $(span))), dtype=tl.float32) + tl.load($(latent) + ((((r69_z / $(block)) % $(8)) * $(block)) + (((r69_z / $(span)) % $(span)) * $(span)) + (r69_z % $(span))), dtype=tl.float32))
    r69_value = r69_value.to(tl.float32)
    r69_value = tl.broadcast_to(r69_value, [$(rows)])
    tl.store($(out) + r69_z, r69_value)
  }

def offset : Segment → Nat
  | .first => 324
  | .middle => 418
  | .last => 512

private abbrev sumChunk (seg : Segment) := (body.drop (offset seg + 32)).take 5

abbrev chunk (seg : Segment) := (ForwardLayout.donor.drop (offset seg)).take 37

private theorem source (seg : Segment) :
    ProgramCorrespondence (names seg) (code seg (size seg)).surfaceBody (sumChunk seg) := by
  cases seg <;> prove_gradient_correspondence

private def evaluate (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (code seg rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word)
    (out : rows ≤ limits (target seg)) (rot : size seg ≤ limits (ForwardRotaryScore.target seg))
    (lat : size seg ≤ limits (ForwardLatentScore.target seg)) :
    Safety.traceSafeList (backend rest) limits (code seg rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le out
    | exact Nat.lt_of_lt_of_le (by cases seg <;> simp only [width, area, size] at * <;> omega) rot
    | exact Nat.lt_of_lt_of_le (by cases seg <;> simp only [width, area, size] at * <;> omega) lat

private theorem words (rest : Algebra Word) (seg : Segment) (s : State Word)
    (rot : ForwardRotaryScore.Scores seg s) (lat : ForwardLatentScore.Scores seg s) :
    MemoryAs (evaluate rest seg (size seg) s).val (target seg) (size seg) (fun _ => fp scoreWord) := by
  intro i live
  have address : i / area seg % 8 * area seg + i / width seg % width seg * width seg + i % width seg = i := by
    cases seg <;> simp only [width, area, size] at * <;> omega
  simp only [evaluate]
  rw [dense_at (size seg) (target seg) _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, read_fp]
  have latentBound : i < ForwardLatentScore.size seg := by
    simpa only [size, area, ForwardLatentScore.size, Nat.mul_assoc] using live
  rw [address, rot i live, lat i latentBound]
  change fp (FP.add .ieeeValue zero32 scoreWord) = fp scoreWord
  exact congrArg fp ForwardScoreWords.add_scores

abbrev Result (seg : Segment) (s : State Word) :=
  MemoryAs s (target seg) (size seg) (fun _ => fp scoreWord)

attribute [local irreducible] evaluate relabel local_mla_fa4_absorb_reuse_varlen_dx.Kernels.candidate in
private theorem sum (rest : Algebra Word) (seg : Segment) (s : State Word)
    (rot : ForwardRotaryScore.Scores seg s) (lat : ForwardLatentScore.Scores seg s) :
    ∃ t, Trace (backend rest) limits (sumChunk seg) s t ∧ Result seg t := by
  let ren := names seg
  let seed := relabel ren.symm s
  let t := evaluate rest seg (size seg) seed
  have caps : sourceBounds ren limits = limits := rfl
  have r : ForwardRotaryScore.Scores seg seed :=
    fun i live => (relabel_mem ren.symm s (ForwardRotaryScore.target seg) i).trans (rot i live)
  have l : ForwardLatentScore.Scores seg seed :=
    fun i live => (relabel_mem ren.symm s (ForwardLatentScore.target seg) i).trans (lat i live)
  have outs := words rest seg seed r l
  refine ⟨relabel ren t.val, (source seg).transfer_trace (backend rest) limits s t.val t.property
    (caps.symm ▸ safe rest seg _ seed (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)),
    fun i live => (relabel_mem ren t.val (target seg) i).trans (outs i live)⟩

structure Inputs (s : State Word) : Prop where
  rotaryQuery : ForwardPacks.Input .rotaryQuery s
  rotaryKey : ForwardPacks.Input .rotaryKey s
  latentQuery : ForwardPacks.Input .latentQuery s
  latentKey : ForwardPacks.Input .latentKey s

private theorem keep_input {M : Algebra Word} {s t : State Word} {code : List ComputeStmt} {k : ForwardPacks.Operand}
    (ran : Trace M limits code s t) (read : ForwardPacks.Input k s)
    (unchanged : code.all (avoids (ForwardPacks.origin k)) = Bool.true) : ForwardPacks.Input k t := by
  intro i live
  obtain ⟨v, word, info⟩ := read i live
  exact ⟨v, (preserved M _ i code unchanged s t ran.ran).trans word, info⟩

theorem keep_inputs {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace M limits code s t) (read : Inputs s)
    (q : code.all (avoids (ForwardPacks.origin .rotaryQuery)) = Bool.true)
    (k : code.all (avoids (ForwardPacks.origin .rotaryKey)) = Bool.true)
    (l : code.all (avoids (ForwardPacks.origin .latentQuery)) = Bool.true)
    (m : code.all (avoids (ForwardPacks.origin .latentKey)) = Bool.true) : Inputs t :=
  ⟨keep_input ran read.rotaryQuery q, keep_input ran read.rotaryKey k, keep_input ran read.latentQuery l,
    keep_input ran read.latentKey m⟩

private theorem keep_packed {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {seg : Segment} {k : ForwardPacks.Operand} (ran : Trace M limits code s t)
    (read : ForwardPacks.Packed seg k s)
    (unchanged : code.all (avoids (ForwardPacks.target seg k)) = Bool.true) : ForwardPacks.Packed seg k t := by
  intro i live
  obtain ⟨v, word, info⟩ := read i live
  exact ⟨v, (preserved M _ i code unchanged s t ran.ran).trans word, info⟩

private theorem layout (seg : Segment) :
    RotaryQueryPack.chunk seg ++ (ForwardPacks.chunk seg .rotaryKey ++
      (ForwardRotaryScore.chunk seg ++ (ForwardPacks.chunk seg .latentQuery ++
        (ForwardPacks.chunk seg .latentKey ++ (ForwardLatentScore.chunk seg ++ sumChunk seg))))) = chunk seg := by
  cases seg <;> rfl

attribute [local irreducible] local_mla_fa4_absorb_reuse_varlen_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word) (data : Inputs s) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Result seg t := by
  obtain ⟨a, pq, q⟩ := RotaryQueryPack.execute rest seg s data.rotaryQuery
  obtain ⟨b, pk, k⟩ := ForwardPacks.execute rest seg .rotaryKey a
    (keep_input pq data.rotaryKey (by cases seg <;> decide +kernel))
  obtain ⟨c, dotRotary, rot⟩ := ForwardRotaryScore.execute rest seg b
    (keep_packed pk q (by cases seg <;> decide +kernel)) k
  have beforeLatent := pq.concat (pk.concat dotRotary)
  obtain ⟨d, lq, l⟩ := ForwardPacks.execute rest seg .latentQuery c
    (keep_input beforeLatent data.latentQuery (by cases seg <;> decide +kernel))
  obtain ⟨e, lk, m⟩ := ForwardPacks.execute rest seg .latentKey d
    (keep_input (beforeLatent.concat lq) data.latentKey (by cases seg <;> decide +kernel))
  obtain ⟨f, dotLatent, lat⟩ := ForwardLatentScore.execute rest seg e
    (keep_packed lk l (by cases seg <;> decide +kernel)) m
  obtain ⟨t, added, scores⟩ := sum rest seg f
    (keep (lq.concat (lk.concat dotLatent)) (by cases seg <;> decide +kernel) rot) lat
  exact ⟨t, pin (pq.concat (pk.concat (dotRotary.concat (lq.concat (lk.concat
    (dotLatent.concat added)))))) (layout seg), scores⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.ForwardScores
