import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceValueDots
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidateBackward
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceProbabilityAdjoint

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 reduceIndex)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp read_bf read_fp canonical_fp32_load sum_fp32 sum_real scoreScale
   mapped_literals strict_zero)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open SparseReferenceValueDots (Half)
open SparseQueryPrefix (backend)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open VeriTile.Triton.FP.NonAbsorbWideScore (witnessRest)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientWords (zero_probability_product)
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)
open VeriTile.Triton.FP.FA4MLA (foldl_fixed)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

open local_mla_fa4_nonabsorb_wgrad.CandidateProbabilityWords (query key)
open local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability (probability)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

inductive Stage where
  | widen | differentiate | mask | scale

structure Layout where
  offset : Nat
  count : Nat
  left : RegionName
  leftSize : Nat
  right : RegionName
  rightSize : Nat
  output : RegionName

def layout : Half → Stage → Layout
  | .later, .widen => ⟨394, 5, "vbmm_7", 131072, "", 0, "vto_copy_27"⟩
  | .later, .differentiate => ⟨399, 10, "vto_copy_27", 131072, "vsoftmax_1", 131072, "vsoftmax_backward_data"⟩
  | .later, .mask => ⟨409, 5, "vsoftmax_backward_data", 131072, "vgt_1", 16384, "vmasked_fill_4"⟩
  | .later, .scale => ⟨414, 5, "vmasked_fill_4", 131072, "", 0, "vmul_21"⟩
  | .earlier, .widen => ⟨446, 5, "vbmm_10", 131072, "", 0, "vto_copy_29"⟩
  | .earlier, .differentiate => ⟨451, 10, "vto_copy_29", 131072, "vsoftmax", 131072, "vsoftmax_backward_data_1"⟩
  | .earlier, .mask => ⟨461, 5, "vsoftmax_backward_data_1", 131072, "vgt", 16384, "vmasked_fill_5"⟩
  | .earlier, .scale => ⟨466, 5, "vmasked_fill_5", 131072, "", 0, "vmul_22"⟩

private def code (rows : Nat) (half : Half) (stage : Stage) : ComputeKernel :=
  let left := (layout half stage).left
  let right := (layout half stage).right
  let dst := (layout half stage).output
  match half, stage with
  | .later, .widen => triton {
      r76_z = tl.arange($(rows))
      r76_value = tl.load($(left) + ((((r76_z / $(16384)) % $(8)) * $(16384)) + (((r76_z / $(128)) % $(128)) * $(128)) + (r76_z % $(128))), dtype=tl.bfloat16)
      r76_value = r76_value.to(tl.float32)
      r76_value = tl.broadcast_to(r76_value, [$(rows)])
      tl.store($(dst) + r76_z, r76_value)
    }
  | .later, .differentiate => triton {
      r77_z = tl.arange($(rows))
      r77_lane = tl.arange($(128))
      r77_row_values = tl.load($(right) + ((((r77_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r77_z[:, None] / $(128)) % $(128)) * $(128)) + (r77_lane[None, :] % $(128))), dtype=tl.float32)
      r77_row_grad = tl.load($(left) + ((((r77_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r77_z[:, None] / $(128)) % $(128)) * $(128)) + (r77_lane[None, :] % $(128))), dtype=tl.float32)
      r77_weighted = r77_row_grad * r77_row_values
      r77_dot_grad = tl.sum(r77_weighted, axis=1)
      r77_value = (tl.load($(left) + ((((r77_z / $(16384)) % $(8)) * $(16384)) + (((r77_z / $(128)) % $(128)) * $(128)) + (r77_z % $(128))), dtype=tl.float32) - r77_dot_grad) * tl.load($(right) + ((((r77_z / $(16384)) % $(8)) * $(16384)) + (((r77_z / $(128)) % $(128)) * $(128)) + (r77_z % $(128))), dtype=tl.float32)
      r77_value = r77_value.to(tl.float32)
      r77_value = tl.broadcast_to(r77_value, [$(rows)])
      tl.store($(dst) + r77_z, r77_value)
    }
  | .later, .mask => triton {
      r78_z = tl.arange($(rows))
      r78_value = tl.where(tl.load($(right) + ((((r78_z / $(128)) % $(128)) * $(128)) + (r78_z % $(128))), dtype=tl.int1), 0.0, tl.load($(left) + ((((r78_z / $(16384)) % $(8)) * $(16384)) + (((r78_z / $(128)) % $(128)) * $(128)) + (r78_z % $(128))), dtype=tl.float32))
      r78_value = r78_value.to(tl.float32)
      r78_value = tl.broadcast_to(r78_value, [$(rows)])
      tl.store($(dst) + r78_z, r78_value)
    }
  | .later, .scale => triton {
      r79_z = tl.arange($(rows))
      r79_value = (tl.load($(left) + ((((r79_z / $(16384)) % $(8)) * $(16384)) + (((r79_z / $(128)) % $(128)) * $(128)) + (r79_z % $(128))), dtype=tl.float32) * 0.07216878364870322)
      r79_value = r79_value.to(tl.float32)
      r79_value = tl.broadcast_to(r79_value, [$(rows)])
      tl.store($(dst) + r79_z, r79_value)
    }
  | .earlier, .widen => triton {
      r86_z = tl.arange($(rows))
      r86_value = tl.load($(left) + ((((r86_z / $(16384)) % $(8)) * $(16384)) + (((r86_z / $(128)) % $(128)) * $(128)) + (r86_z % $(128))), dtype=tl.bfloat16)
      r86_value = r86_value.to(tl.float32)
      r86_value = tl.broadcast_to(r86_value, [$(rows)])
      tl.store($(dst) + r86_z, r86_value)
    }
  | .earlier, .differentiate => triton {
      r87_z = tl.arange($(rows))
      r87_lane = tl.arange($(128))
      r87_row_values = tl.load($(right) + ((((r87_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r87_z[:, None] / $(128)) % $(128)) * $(128)) + (r87_lane[None, :] % $(128))), dtype=tl.float32)
      r87_row_grad = tl.load($(left) + ((((r87_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r87_z[:, None] / $(128)) % $(128)) * $(128)) + (r87_lane[None, :] % $(128))), dtype=tl.float32)
      r87_weighted = r87_row_grad * r87_row_values
      r87_dot_grad = tl.sum(r87_weighted, axis=1)
      r87_value = (tl.load($(left) + ((((r87_z / $(16384)) % $(8)) * $(16384)) + (((r87_z / $(128)) % $(128)) * $(128)) + (r87_z % $(128))), dtype=tl.float32) - r87_dot_grad) * tl.load($(right) + ((((r87_z / $(16384)) % $(8)) * $(16384)) + (((r87_z / $(128)) % $(128)) * $(128)) + (r87_z % $(128))), dtype=tl.float32)
      r87_value = r87_value.to(tl.float32)
      r87_value = tl.broadcast_to(r87_value, [$(rows)])
      tl.store($(dst) + r87_z, r87_value)
    }
  | .earlier, .mask => triton {
      r88_z = tl.arange($(rows))
      r88_value = tl.where(tl.load($(right) + ((((r88_z / $(128)) % $(128)) * $(128)) + (r88_z % $(128))), dtype=tl.int1), 0.0, tl.load($(left) + ((((r88_z / $(16384)) % $(8)) * $(16384)) + (((r88_z / $(128)) % $(128)) * $(128)) + (r88_z % $(128))), dtype=tl.float32))
      r88_value = r88_value.to(tl.float32)
      r88_value = tl.broadcast_to(r88_value, [$(rows)])
      tl.store($(dst) + r88_z, r88_value)
    }
  | .earlier, .scale => triton {
      r89_z = tl.arange($(rows))
      r89_value = (tl.load($(left) + ((((r89_z / $(16384)) % $(8)) * $(16384)) + (((r89_z / $(128)) % $(128)) * $(128)) + (r89_z % $(128))), dtype=tl.float32) * 0.07216878364870322)
      r89_value = r89_value.to(tl.float32)
      r89_value = tl.broadcast_to(r89_value, [$(rows)])
      tl.store($(dst) + r89_z, r89_value)
    }

private abbrev surface := Kernels.original.surfaceBody
private abbrev limits := BufferBounds.bounds

abbrev registered (half : Half) (stage : Stage) :=
  (surface.drop (layout half stage).offset).take (layout half stage).count

private theorem source (half : Half) (stage : Stage) :
    (code 131072 half stage).surfaceBody = registered half stage := by
  cases half <;> cases stage <;> rfl

def evaluate (rest : Algebra Word) (rows : Nat) (half : Half) (stage : Stage) (s : State Word) :
    {t : State Word // run (backend rest) (code rows half stage).surfaceBody s = some t} := by
  cases half <;> cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, layout, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
       ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
       sum_fp32, sum_real]
     try rfl)

theorem safe (rest : Algebra Word) (rows : Nat) (half : Half) (stage : Stage) (s : State Word) (limits : RegionName → Nat)
    (fits : rows ≤ 131072)
    (left : (layout half stage).leftSize ≤ limits (layout half stage).left)
    (right : (layout half stage).rightSize ≤ limits (layout half stage).right)
    (write : rows ≤ limits (layout half stage).output) :
    Safety.traceSafeList (backend rest) limits (code rows half stage).surfaceBody s := by
  cases half <;> cases stage <;> simp only [layout] at fits left right write
  all_goals
    simp [code, layout, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      sum_fp32, sum_real, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
      Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
      Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    try intro i
    try intro j
    try have inside := i.isLt
    try have lane := j.isLt
    first
    | exact inside.trans_le write
    | refine Nat.lt_of_lt_of_le ?_ left
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ right
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (half : Half) (stage : Stage) (s : State Word) :
    Trace (backend rest) BufferBounds.bounds
       (registered half stage) s
      (evaluate rest 131072 half stage s).val := by
  rw [← source half stage]
  exact ⟨(evaluate ..).property,
    safe rest 131072 half stage s BufferBounds.bounds (Nat.le_refl _)
      (by cases half <;> cases stage <;> decide +kernel) (by cases half <;> cases stage <;> decide +kernel)
      (by cases half <;> cases stage <;> decide +kernel)⟩


private def rowAddress (i lane : Nat) :=
  i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + lane % 128

private theorem shape (i lane : Nat) : rowAddress i lane < 131072 := by
  unfold rowAddress
  omega

private abbrev Probability (s : State Word) (r : RegionName) :=
  MemoryAs s r 131072 (fun i => fp (probability (query i) (key i)))

private theorem retain {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (walk : Trace M BufferBounds.bounds code s t) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i inside => (preserved M r i code frame s t walk.ran).trans (data i inside)

private theorem zero_probability (s : State Word) (r : RegionName) (i : Nat)
    (reads : Probability s r) (inside : i < 131072) :
    FP.mul .ieeeValue zero32 ((s.mem r i).read .real).f32 = zero32 := by
  rw [reads i inside, read_fp]
  exact zero_probability_product (query i) (key i).castSucc

private theorem row_gradient (s : State Word) (gradient probabilities : RegionName) (i : Nat)
    (g : Zero32 s gradient 131072) (p : Probability s probabilities) :
    (List.finRange 128).foldl (fun acc lane => FP.add .ieeeValue acc
      (FP.mul .ieeeValue ((s.mem gradient (rowAddress i lane.val)).read .real).f32
        ((s.mem probabilities (rowAddress i lane.val)).read .real).f32)) zero32 = zero32 := by
  apply foldl_fixed
  intro lane _
  rw [g _ (shape _ _), read_fp]
  change FP.add .ieeeValue zero32 (FP.mul .ieeeValue zero32 _) = _
  rw [zero_probability s probabilities _ p (shape _ _)]
  decide +kernel

private theorem derivative_cell (s : State Word) (gradient probabilities : RegionName) (i : Nat)
    (g : Zero32 s gradient 131072) (p : Probability s probabilities) :
    FP.mul .ieeeValue
      (FP.sub .ieeeValue ((s.mem gradient (rowAddress i (i % 128))).read .real).f32
        ((List.finRange 128).foldl (fun acc lane => FP.add .ieeeValue acc
          (FP.mul .ieeeValue ((s.mem gradient (rowAddress i lane.val)).read .real).f32
            ((s.mem probabilities (rowAddress i lane.val)).read .real).f32)) zero32))
      ((s.mem probabilities (rowAddress i (i % 128))).read .real).f32 = zero32 := by
  rw [row_gradient s gradient probabilities i g p, g _ (shape _ _), read_fp]
  change FP.mul .ieeeValue (FP.sub .ieeeValue zero32 zero32) _ = _
  rw [show FP.sub .ieeeValue zero32 zero32 = zero32 by decide +kernel]
  exact zero_probability s probabilities _ p (shape _ _)

private theorem widen (rest : Algebra Word) (rows : Nat) (half : Half) (s : State Word)
    (input : Zero16 s (layout half .widen).left 131072) :
    Zero32 (evaluate rest rows half .widen s).val (layout half .widen).output rows := by
  intro i live
  cases half <;> simp only [evaluate, layout] at input ⊢
  all_goals
    rw [dense_at rows _ _ _ i live]
    simp only [Fin.val_mk]
    have atCell := input _ (shape i i)
    unfold rowAddress at atCell
    rw [atCell, read_bf]
    exact congrArg fp (by decide +kernel : FP.cast .fp32 .ieeeValue plus16 = zero32)

private theorem differentiate (rest : Algebra Word) (rows : Nat) (half : Half) (s : State Word)
    (g : Zero32 s (layout half .differentiate).left 131072)
    (p : Probability s (layout half .differentiate).right) :
    Zero32 (evaluate rest rows half .differentiate s).val (layout half .differentiate).output rows := by
  intro i live
  have insert (j : Fin 128) :
      reduceIndex (shape := [rows, 128]) 1 Bool.false (⟨i, live⟩, PUnit.unit) j =
        ((⟨i, live⟩ : Fin rows), j, PUnit.unit) := rfl
  cases half <;> simp only [evaluate, layout] at g p ⊢
  all_goals
    rw [dense_at rows _ _ _ i live]
    simpa only [rowAddress, insert, Fin.val_mk, Nat.mod_mod, canonical_fp32_load] using
      congrArg fp (derivative_cell s _ _ i g p)

private theorem mask (rest : Algebra Word) (rows : Nat) (half : Half) (s : State Word)
    (input : Zero32 s (layout half .mask).left 131072) :
    Zero32 (evaluate rest rows half .mask s).val (layout half .mask).output rows := by
  intro i live
  have zero (p : Option ComputeDType) : (backend rest).literal p .real 0.0 = store32 zero32 :=
    (mapped_literals (witnessRest (withKeyWidth rest)) p).2.2.2.2.2.2.2.2.2
  cases half <;> simp only [evaluate, layout] at input ⊢
  all_goals
    rw [dense_at rows _ _ _ i live]
    simp only [Fin.val_mk, canonical_fp32_load]
    split
    · rw [zero]; rfl
    · have atCell := input _ (shape i i)
      unfold rowAddress at atCell
      rw [atCell]
      rfl

private theorem scale (rest : Algebra Word) (rows : Nat) (half : Half) (s : State Word)
    (input : Zero32 s (layout half .scale).left 131072) :
    Zero32 (evaluate rest rows half .scale s).val (layout half .scale).output rows := by
  intro i live
  have scaleWord : (backend rest).literal (some .fp32) .real 0.07216878364870322 = store32 scoreScale :=
    (mapped_literals (witnessRest (withKeyWidth rest)) (some .fp32)).2.2.2.2.2.2.2.1
  cases half <;> simp only [evaluate, layout] at input ⊢
  all_goals
    rw [dense_at rows _ _ _ i live]
    simp only [Fin.val_mk, canonical_fp32_load]
    have atCell := input _ (shape i i)
    unfold rowAddress at atCell
    rw [atCell, read_fp, scaleWord]
    exact congrArg fp (show FP.mul .ieeeValue zero32 scoreScale = zero32 by decide +kernel)

abbrev first (half : Half) := (layout half .widen).offset
abbrev firstInput (half : Half) := (layout half .widen).left
abbrev probabilities (half : Half) := (layout half .differentiate).right
abbrev output (half : Half) := (layout half .scale).output

private theorem partition (half : Half) :
    registered half .widen ++ (registered half .differentiate ++
      (registered half .mask ++ registered half .scale)) =
      (surface.drop (first half)).take 25 := by
  cases half <;> rfl

attribute [local irreducible] evaluate Kernels.original in
theorem forward (rest : Algebra Word) (half : Half) (s : State Word)
    (gradient : Zero16 s (firstInput half) 131072) (prob : Probability s (probabilities half)) :
    ∃ t, Trace (backend rest) limits ((surface.drop (first half)).take 25) s t ∧
      Zero32 t (output half) 131072 := by
  let a := (evaluate rest 131072 half .widen s).val
  let b := (evaluate rest 131072 half .differentiate a).val
  let c := (evaluate rest 131072 half .mask b).val
  let t := (evaluate rest 131072 half .scale c).val
  have firstRun := execute rest half .widen s
  have widened : Zero32 a (layout half .differentiate).left 131072 := by
    have word := widen rest 131072 half s gradient
    cases half <;> exact word
  have retained := retain firstRun (by cases half <;> decide +kernel) prob
  have adjoint : Zero32 b (layout half .mask).left 131072 := by
    have word := differentiate rest 131072 half a widened retained
    cases half <;> exact word
  have masked : Zero32 c (layout half .scale).left 131072 := by
    have word := mask rest 131072 half b adjoint
    cases half <;> exact word
  exact ⟨t, pin (firstRun.concat ((execute rest half .differentiate a).concat
    ((execute rest half .mask b).concat (execute rest half .scale c)))) (partition half),
    scale rest 131072 half c masked⟩

#axiomsClean execute
#axiomsClean forward
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceProbabilityAdjoint
