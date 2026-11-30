import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateSinkProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateGradientReduction

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 reduceIndex)
open VeriTile.Triton.FP.FA4MLA (foldl_fixed)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp read_fp read_bf canonical_fp32_load sum_fp32 sum_real)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.StaticRegionFrame (avoidsRegion run_preserves)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_absorb_sink_dsink.CandidateSinkProbability (probabilityRegion)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

inductive Stage where
  | upstream | values | product | rows | weighted | heads | negate

structure Layout where
  offset : Nat
  statements : Nat
  extent : Nat
  left : RegionName
  leftExtent : Nat
  right : RegionName
  rightExtent : Nat
  result : RegionName

def layout : Sequence → Stage → Layout
  | .first, .upstream => ⟨456, 5, 262144, "candidate_vmm_8", 524288, "", 0, "candidate_vto_copy_46"⟩
  | .first, .values => ⟨461, 5, 262144, "candidate_vcat_9", 524288, "", 0, "candidate_vto_copy_47"⟩
  | .first, .product => ⟨466, 5, 262144, "candidate_vto_copy_46", 262144, "candidate_vto_copy_47", 262144, "candidate_vmul_25"⟩
  | .first, .rows => ⟨471, 6, 1024, "candidate_vmul_25", 262144, "", 0, "candidate_vsum_1"⟩
  | .first, .weighted => ⟨492, 5, 1024, "candidate_vexp_1", 1024, "candidate_vsum_1", 1024, "candidate_vmul_29"⟩
  | .first, .heads => ⟨497, 6, 8, "candidate_vmul_29", 1024, "", 0, "candidate_vsum_2"⟩
  | .first, .negate => ⟨503, 5, 8, "candidate_vsum_2", 8, "", 0, "candidate_vneg"⟩
  | .second, .upstream => ⟨508, 5, 262144, "candidate_vmm_8", 524288, "", 0, "candidate_vto_copy_55"⟩
  | .second, .values => ⟨513, 5, 262144, "candidate_vcat_9", 524288, "", 0, "candidate_vto_copy_56"⟩
  | .second, .product => ⟨518, 5, 262144, "candidate_vto_copy_55", 262144, "candidate_vto_copy_56", 262144, "candidate_vmul_31"⟩
  | .second, .rows => ⟨523, 6, 1024, "candidate_vmul_31", 262144, "", 0, "candidate_vsum_3"⟩
  | .second, .weighted => ⟨544, 5, 1024, "candidate_vexp_3", 1024, "candidate_vsum_3", 1024, "candidate_vmul_35"⟩
  | .second, .heads => ⟨549, 6, 8, "candidate_vmul_35", 1024, "", 0, "candidate_vsum_4"⟩
  | .second, .negate => ⟨555, 5, 8, "candidate_vsum_4", 8, "", 0, "candidate_vneg_1"⟩

private abbrev limits := WitnessInput.bounds
private abbrev surface := Kernels.candidate.surfaceBody
private abbrev backend (rest : Algebra Word) :=
  ReferenceExecution.arithmetic (local_mla_fa4_absorb_sink_dsink.CandidateLogWord.withLog rest)

private def code (rows : Nat) (seq : Sequence) (stage : Stage) : ComputeKernel :=
  let candidate_vcat_9_ptr : RegionName := "candidate_vcat_9"
  let candidate_vexp_1_ptr : RegionName := "candidate_vexp_1"
  let candidate_vexp_3_ptr : RegionName := "candidate_vexp_3"
  let candidate_vmm_8_ptr : RegionName := "candidate_vmm_8"
  let candidate_vmul_25_ptr : RegionName := "candidate_vmul_25"
  let candidate_vmul_29_ptr : RegionName := "candidate_vmul_29"
  let candidate_vmul_31_ptr : RegionName := "candidate_vmul_31"
  let candidate_vmul_35_ptr : RegionName := "candidate_vmul_35"
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  let candidate_vneg_1_ptr : RegionName := "candidate_vneg_1"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  let candidate_vsum_4_ptr : RegionName := "candidate_vsum_4"
  let candidate_vto_copy_46_ptr : RegionName := "candidate_vto_copy_46"
  let candidate_vto_copy_47_ptr : RegionName := "candidate_vto_copy_47"
  let candidate_vto_copy_55_ptr : RegionName := "candidate_vto_copy_55"
  let candidate_vto_copy_56_ptr : RegionName := "candidate_vto_copy_56"
  match seq, stage with
  | .first, .upstream => triton {
      r86_z = tl.arange($(rows))
      r86_value = tl.load($(candidate_vmm_8_ptr) + ((((r86_z / $(256)) % $(128)) * $(2048)) + (((r86_z / $(32768)) % $(8)) * $(256)) + (r86_z % $(256))), dtype=tl.bfloat16)
      r86_value = r86_value.to(tl.float32)
      r86_value = tl.broadcast_to(r86_value, [$(rows)])
      tl.store($(candidate_vto_copy_46_ptr) + r86_z, r86_value)
    }
  | .first, .values => triton {
      r87_z = tl.arange($(rows))
      r87_value = tl.load($(candidate_vcat_9_ptr) + ((((r87_z / $(256)) % $(128)) * $(2048)) + (((r87_z / $(32768)) % $(8)) * $(256)) + (r87_z % $(256))), dtype=tl.bfloat16)
      r87_value = r87_value.to(tl.float32)
      r87_value = tl.broadcast_to(r87_value, [$(rows)])
      tl.store($(candidate_vto_copy_47_ptr) + r87_z, r87_value)
    }
  | .first, .product => triton {
      r88_z = tl.arange($(rows))
      r88_value = (tl.load($(candidate_vto_copy_46_ptr) + ((((r88_z / $(32768)) % $(8)) * $(32768)) + (((r88_z / $(256)) % $(128)) * $(256)) + (r88_z % $(256))), dtype=tl.float32) * tl.load($(candidate_vto_copy_47_ptr) + ((((r88_z / $(32768)) % $(8)) * $(32768)) + (((r88_z / $(256)) % $(128)) * $(256)) + (r88_z % $(256))), dtype=tl.float32))
      r88_value = r88_value.to(tl.float32)
      r88_value = tl.broadcast_to(r88_value, [$(rows)])
      tl.store($(candidate_vmul_25_ptr) + r88_z, r88_value)
    }
  | .first, .rows => triton {
      r89_z = tl.arange($(rows))
      r89_lane = tl.arange($(256))
      r89_value = tl.sum(tl.load($(candidate_vmul_25_ptr) + ((((r89_z[:, None] / $(128)) % $(8)) * $(32768)) + ((r89_z[:, None] % $(128)) * $(256)) + r89_lane[None, :]), dtype=tl.float32), axis=1)
      r89_value = r89_value.to(tl.float32)
      r89_value = tl.broadcast_to(r89_value, [$(rows)])
      tl.store($(candidate_vsum_1_ptr) + r89_z, r89_value)
    }
  | .first, .weighted => triton {
      r93_z = tl.arange($(rows))
      r93_value = (tl.load($(candidate_vexp_1_ptr) + ((((r93_z / $(128)) % $(8)) * $(128)) + (r93_z % $(128))), dtype=tl.float32) * tl.load($(candidate_vsum_1_ptr) + ((((r93_z / $(128)) % $(8)) * $(128)) + (r93_z % $(128))), dtype=tl.float32))
      r93_value = r93_value.to(tl.float32)
      r93_value = tl.broadcast_to(r93_value, [$(rows)])
      tl.store($(candidate_vmul_29_ptr) + r93_z, r93_value)
    }
  | .first, .heads => triton {
      r94_z = tl.arange($(rows))
      r94_lane = tl.arange($(128))
      r94_value = tl.sum(tl.load($(candidate_vmul_29_ptr) + ((r94_z[:, None] * $(128)) + r94_lane[None, :]), dtype=tl.float32), axis=1)
      r94_value = r94_value.to(tl.float32)
      r94_value = tl.broadcast_to(r94_value, [$(rows)])
      tl.store($(candidate_vsum_2_ptr) + r94_z, r94_value)
    }
  | .first, .negate => triton {
      r95_z = tl.arange($(rows))
      r95_value = -tl.load($(candidate_vsum_2_ptr) + r95_z, dtype=tl.float32)
      r95_value = r95_value.to(tl.float32)
      r95_value = tl.broadcast_to(r95_value, [$(rows)])
      tl.store($(candidate_vneg_ptr) + r95_z, r95_value)
    }
  | .second, .upstream => triton {
      r96_z = tl.arange($(rows))
      r96_value = tl.load($(candidate_vmm_8_ptr) + ((((r96_z / $(256)) % $(128)) * $(2048)) + (((r96_z / $(32768)) % $(8)) * $(256)) + (r96_z % $(256)) + $(262144)), dtype=tl.bfloat16)
      r96_value = r96_value.to(tl.float32)
      r96_value = tl.broadcast_to(r96_value, [$(rows)])
      tl.store($(candidate_vto_copy_55_ptr) + r96_z, r96_value)
    }
  | .second, .values => triton {
      r97_z = tl.arange($(rows))
      r97_value = tl.load($(candidate_vcat_9_ptr) + ((((r97_z / $(256)) % $(128)) * $(2048)) + (((r97_z / $(32768)) % $(8)) * $(256)) + (r97_z % $(256)) + $(262144)), dtype=tl.bfloat16)
      r97_value = r97_value.to(tl.float32)
      r97_value = tl.broadcast_to(r97_value, [$(rows)])
      tl.store($(candidate_vto_copy_56_ptr) + r97_z, r97_value)
    }
  | .second, .product => triton {
      r98_z = tl.arange($(rows))
      r98_value = (tl.load($(candidate_vto_copy_55_ptr) + ((((r98_z / $(32768)) % $(8)) * $(32768)) + (((r98_z / $(256)) % $(128)) * $(256)) + (r98_z % $(256))), dtype=tl.float32) * tl.load($(candidate_vto_copy_56_ptr) + ((((r98_z / $(32768)) % $(8)) * $(32768)) + (((r98_z / $(256)) % $(128)) * $(256)) + (r98_z % $(256))), dtype=tl.float32))
      r98_value = r98_value.to(tl.float32)
      r98_value = tl.broadcast_to(r98_value, [$(rows)])
      tl.store($(candidate_vmul_31_ptr) + r98_z, r98_value)
    }
  | .second, .rows => triton {
      r99_z = tl.arange($(rows))
      r99_lane = tl.arange($(256))
      r99_value = tl.sum(tl.load($(candidate_vmul_31_ptr) + ((((r99_z[:, None] / $(128)) % $(8)) * $(32768)) + ((r99_z[:, None] % $(128)) * $(256)) + r99_lane[None, :]), dtype=tl.float32), axis=1)
      r99_value = r99_value.to(tl.float32)
      r99_value = tl.broadcast_to(r99_value, [$(rows)])
      tl.store($(candidate_vsum_3_ptr) + r99_z, r99_value)
    }
  | .second, .weighted => triton {
      r103_z = tl.arange($(rows))
      r103_value = (tl.load($(candidate_vexp_3_ptr) + ((((r103_z / $(128)) % $(8)) * $(128)) + (r103_z % $(128))), dtype=tl.float32) * tl.load($(candidate_vsum_3_ptr) + ((((r103_z / $(128)) % $(8)) * $(128)) + (r103_z % $(128))), dtype=tl.float32))
      r103_value = r103_value.to(tl.float32)
      r103_value = tl.broadcast_to(r103_value, [$(rows)])
      tl.store($(candidate_vmul_35_ptr) + r103_z, r103_value)
    }
  | .second, .heads => triton {
      r104_z = tl.arange($(rows))
      r104_lane = tl.arange($(128))
      r104_value = tl.sum(tl.load($(candidate_vmul_35_ptr) + ((r104_z[:, None] * $(128)) + r104_lane[None, :]), dtype=tl.float32), axis=1)
      r104_value = r104_value.to(tl.float32)
      r104_value = tl.broadcast_to(r104_value, [$(rows)])
      tl.store($(candidate_vsum_4_ptr) + r104_z, r104_value)
    }
  | .second, .negate => triton {
      r105_z = tl.arange($(rows))
      r105_value = -tl.load($(candidate_vsum_4_ptr) + r105_z, dtype=tl.float32)
      r105_value = r105_value.to(tl.float32)
      r105_value = tl.broadcast_to(r105_value, [$(rows)])
      tl.store($(candidate_vneg_1_ptr) + r105_z, r105_value)
    }

private abbrev source (seq : Sequence) (stage : Stage) :=
  (surface.drop (layout seq stage).offset).take (layout seq stage).statements

private theorem fixed (seq : Sequence) (stage : Stage) :
    (code (layout seq stage).extent seq stage).surfaceBody = source seq stage := by
  cases seq <;> cases stage <;> rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (seq : Sequence) (stage : Stage) (s : State Word) :
    {t : State Word // run (backend rest) (code rows seq stage).surfaceBody s = some t} := by
  cases seq <;> cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
       Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
       TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
       TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real]
     try rfl)

private theorem safe (rest : Algebra Word) (rows : Nat) (seq : Sequence) (stage : Stage) (s : State Word)
    (fit : rows ≤ (layout seq stage).extent)
    (left : (layout seq stage).leftExtent ≤ limits (layout seq stage).left)
    (right : (layout seq stage).rightExtent ≤ limits (layout seq stage).right)
    (out : rows ≤ limits (layout seq stage).result) :
    Safety.traceSafeList (backend rest) limits (code rows seq stage).surfaceBody s := by
  cases seq <;> cases stage <;> simp only [layout] at fit left right out
  all_goals
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
      Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
    repeat' constructor
    all_goals
      try intro i
      try intro j
      try have live := i.isLt
      try have lane := j.isLt
      first | exact live.trans_le out | exact Nat.lt_of_lt_of_le (by omega) left |
        exact Nat.lt_of_lt_of_le (by omega) right

private def widenOffset (seq : Sequence) (i : Nat) : Nat :=
  i / 256 % 128 * 2048 + i / 32768 % 8 * 256 + i % 256 +
    (match seq with | .first => 0 | .second => 262144)

private theorem widen_offset (seq : Sequence) (i : Nat) : widenOffset seq i < 524288 := by
  cases seq <;> simp only [widenOffset] <;> omega

private theorem widen_zero (rest : Algebra Word) (s : State Word) (seq : Sequence)
    (source : RegionName) (i : Nat)
    (known : MemoryAs s source 524288 (fun _ => bf plus16)) :
    Cell.mk .real ((backend rest).cast (some .fp32) .bf16 .real ((s.mem source (widenOffset seq i)).read .bf16)) =
      fp zero32 := by
  rw [known _ (widen_offset seq i), read_bf]
  have widened : FP.cast .fp32 .ieeeValue plus16 = zero32 := by decide +kernel
  exact congrArg fp widened

private theorem upstream_word (rest : Algebra Word) (rows : Nat) (seq : Sequence) (s : State Word)
    (known : MemoryAs s "candidate_vmm_8" 524288 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows seq .upstream s).val (layout seq .upstream).result rows (fun _ => fp zero32) := by
  intro i live
  cases seq <;> simp only [evaluate, layout]
  · rw [dense_at rows "candidate_vto_copy_46" _ _ i live]
    exact widen_zero rest s .first _ i known
  · rw [dense_at rows "candidate_vto_copy_55" _ _ i live]
    exact widen_zero rest s .second _ i known

private theorem values_word (rest : Algebra Word) (rows : Nat) (seq : Sequence) (s : State Word)
    (known : MemoryAs s "candidate_vcat_9" 524288 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows seq .values s).val (layout seq .values).result rows (fun _ => fp zero32) := by
  intro i live
  cases seq <;> simp only [evaluate, layout]
  · rw [dense_at rows "candidate_vto_copy_47" _ _ i live]
    exact widen_zero rest s .first _ i known
  · rw [dense_at rows "candidate_vto_copy_56" _ _ i live]
    exact widen_zero rest s .second _ i known

private theorem mul_cell (s : State Word) (a b : RegionName) (n i : Nat) (inside : i < n)
    (left : MemoryAs s a n (fun _ => fp zero32)) (right : MemoryAs s b n (fun _ => fp zero32)) :
    fp (FP.mul .ieeeValue ((s.mem a i).read .real).f32 ((s.mem b i).read .real).f32) = fp zero32 := by
  rw [left i inside, right i inside, read_fp]
  have product : FP.mul .ieeeValue zero32 zero32 = zero32 := by decide +kernel
  exact congrArg fp product

private theorem product_word (rest : Algebra Word) (rows : Nat) (seq : Sequence) (s : State Word)
    (left : MemoryAs s (layout seq .product).left 262144 (fun _ => fp zero32))
    (right : MemoryAs s (layout seq .product).right 262144 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows seq .product s).val (layout seq .product).result rows (fun _ => fp zero32) := by
  intro i live
  let address := i / 32768 % 8 * 32768 + i / 256 % 128 * 256 + i % 256
  have fit : address < 262144 := by dsimp [address]; omega
  cases seq <;> simp only [evaluate, layout]
  · rw [dense_at rows "candidate_vmul_25" _ _ i live]
    exact mul_cell s _ _ _ address fit left right
  · rw [dense_at rows "candidate_vmul_31" _ _ i live]
    exact mul_cell s _ _ _ address fit left right

private theorem weighted_word (rest : Algebra Word) (rows : Nat) (seq : Sequence) (s : State Word)
    (left : MemoryAs s (layout seq .weighted).left 1024 (fun _ => fp zero32))
    (right : MemoryAs s (layout seq .weighted).right 1024 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows seq .weighted s).val (layout seq .weighted).result rows (fun _ => fp zero32) := by
  intro i live
  let address := i / 128 % 8 * 128 + i % 128
  have fit : address < 1024 := by dsimp [address]; omega
  cases seq <;> simp only [evaluate, layout]
  · rw [dense_at rows "candidate_vmul_29" _ _ i live]
    exact mul_cell s _ _ _ address fit left right
  · rw [dense_at rows "candidate_vmul_35" _ _ i live]
    exact mul_cell s _ _ _ address fit left right

private theorem zero_fold {width : Nat} (read : Fin width → FP.Value .fp32) (zero : ∀ i, read i = zero32) :
    (List.finRange width).foldl (fun a i => FP.add .ieeeValue a (read i)) zero32 = zero32 := by
  apply foldl_fixed
  intro i _
  rw [zero]
  decide +kernel

private def rowAddress (i j : Nat) := i / 128 % 8 * 32768 + i % 128 * 256 + j

private theorem row_word (rest : Algebra Word) (rows : Nat) (seq : Sequence) (s : State Word)
    (left : MemoryAs s (layout seq .rows).left 262144 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows seq .rows s).val (layout seq .rows).result rows (fun _ => fp zero32) := by
  intro i live
  have reduced : (List.finRange 256).foldl
      (fun a j => FP.add .ieeeValue a ((s.mem (layout seq .rows).left (rowAddress i j.val)).read .real).f32) zero32 =
        zero32 := by
    apply zero_fold
    intro j
    have lane := j.isLt
    rw [left _ (by unfold rowAddress; omega), read_fp]
    rfl
  have insertion (j : Fin 256) :
      reduceIndex (shape := [rows, 256]) 1 Bool.false (⟨i, live⟩, PUnit.unit) j =
        ((⟨i, live⟩ : Fin rows), j, PUnit.unit) := rfl
  cases seq <;> simp only [evaluate, layout]
  · rw [dense_at rows "candidate_vsum_1" _ _ i live]
    simpa only [insertion, rowAddress, layout, canonical_fp32_load] using congrArg fp reduced
  · rw [dense_at rows "candidate_vsum_3" _ _ i live]
    simpa only [insertion, rowAddress, layout, canonical_fp32_load] using congrArg fp reduced

private theorem head_word (rest : Algebra Word) (rows : Nat) (seq : Sequence) (s : State Word)
    (fit : rows ≤ 8)
    (left : MemoryAs s (layout seq .heads).left 1024 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows seq .heads s).val (layout seq .heads).result rows (fun _ => fp zero32) := by
  intro i live
  have reduced : (List.finRange 128).foldl
      (fun a j => FP.add .ieeeValue a ((s.mem (layout seq .heads).left (i * 128 + j.val)).read .real).f32) zero32 =
        zero32 := by
    apply zero_fold
    intro j
    have lane := j.isLt
    rw [left _ (by omega), read_fp]
    rfl
  have insertion (j : Fin 128) :
      reduceIndex (shape := [rows, 128]) 1 Bool.false (⟨i, live⟩, PUnit.unit) j =
        ((⟨i, live⟩ : Fin rows), j, PUnit.unit) := rfl
  cases seq <;> simp only [evaluate, layout]
  · rw [dense_at rows "candidate_vsum_2" _ _ i live]
    simpa only [insertion, layout, canonical_fp32_load] using congrArg fp reduced
  · rw [dense_at rows "candidate_vsum_4" _ _ i live]
    simpa only [insertion, layout, canonical_fp32_load] using congrArg fp reduced

private theorem negated_word (rest : Algebra Word) (rows : Nat) (seq : Sequence) (s : State Word)
    (fit : rows ≤ 8) (left : MemoryAs s (layout seq .negate).left 8 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows seq .negate s).val (layout seq .negate).result rows
      (fun _ => fp (zero32.neg)) := by
  intro i live
  cases seq
  · simp only [evaluate, layout] at left ⊢
    rw [dense_at rows "candidate_vneg" _ _ i live, left _ (live.trans_le fit), read_fp]
    rfl
  · simp only [evaluate, layout] at left ⊢
    rw [dense_at rows "candidate_vneg_1" _ _ i live, left _ (live.trans_le fit), read_fp]
    rfl

attribute [local irreducible] evaluate Kernels.candidate in
private theorem run_stage (rest : Algebra Word) (seq : Sequence) (stage : Stage) (s : State Word) :
    Trace (backend rest) limits (source seq stage) s (evaluate rest (layout seq stage).extent seq stage s).val := by
  have exactRun : Trace (backend rest) limits (code (layout seq stage).extent seq stage).surfaceBody s
      (evaluate rest (layout seq stage).extent seq stage s).val :=
    ⟨(evaluate rest (layout seq stage).extent seq stage s).property,
    safe rest (layout seq stage).extent seq stage s (Nat.le_refl _)
      (by cases seq <;> cases stage <;> decide +kernel)
      (by cases seq <;> cases stage <;> decide +kernel)
      (by cases seq <;> cases stage <;> decide +kernel)⟩
  exact pin exactRun (fixed seq stage)

#axiomsClean fixed
#axiomsClean safe
#axiomsClean upstream_word
#axiomsClean values_word
#axiomsClean product_word
#axiomsClean weighted_word
#axiomsClean row_word
#axiomsClean head_word
#axiomsClean negated_word
#axiomsClean run_stage

private abbrev zeroWritten (seq : Sequence) (stage : Stage) (s : State Word) :=
  MemoryAs s (layout seq stage).result (layout seq stage).extent (fun _ => fp zero32)

private abbrev stageState (rest : Algebra Word) (seq : Sequence) (stage : Stage) (s : State Word) :=
  (evaluate rest (layout seq stage).extent seq stage s).val

private theorem preserve {M : Algebra Word} {body : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M limits body s t) (avoids : body.all (avoidsRegion r) = Bool.true)
    (known : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i live => (run_preserves M avoids ran.ran i).trans (known i live)

private theorem prefix_source (seq : Sequence) :
    source seq .upstream ++ (source seq .values ++ ((surface.drop (layout seq .product).offset).take 11)) =
      (surface.drop (layout seq .upstream).offset).take 21 := by cases seq <;> rfl

private theorem suffix_source (seq : Sequence) :
    source seq .weighted ++ (source seq .heads ++ source seq .negate) =
      (surface.drop (layout seq .weighted).offset).take 16 := by cases seq <;> rfl

attribute [local irreducible] evaluate Kernels.candidate in
private theorem upstream_run (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (known : MemoryAs s "candidate_vmm_8" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (source seq .upstream) s t ∧ zeroWritten seq .upstream t := by
  have words := upstream_word rest (layout seq .upstream).extent seq s known
  exact ⟨stageState rest seq .upstream s, run_stage rest seq .upstream s, words⟩

attribute [local irreducible] evaluate Kernels.candidate in
private theorem values_run (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (known : MemoryAs s "candidate_vcat_9" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (source seq .values) s t ∧ zeroWritten seq .values t := by
  have words := values_word rest (layout seq .values).extent seq s known
  exact ⟨stageState rest seq .values s, run_stage rest seq .values s, words⟩

attribute [local irreducible] evaluate Kernels.candidate in
private theorem product_run (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (left : zeroWritten seq .upstream s) (right : zeroWritten seq .values s) :
    ∃ t, Trace (backend rest) limits (source seq .product) s t ∧ zeroWritten seq .product t := by
  have words : zeroWritten seq .product (stageState rest seq .product s) := by
    apply product_word
    · cases seq <;> exact left
    · cases seq <;> exact right
  exact ⟨stageState rest seq .product s, run_stage rest seq .product s, words⟩

attribute [local irreducible] evaluate Kernels.candidate in
private theorem row_run (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (left : zeroWritten seq .product s) :
    ∃ t, Trace (backend rest) limits (source seq .rows) s t ∧ zeroWritten seq .rows t := by
  have words : zeroWritten seq .rows (stageState rest seq .rows s) := by
    apply row_word
    cases seq <;> exact left
  exact ⟨stageState rest seq .rows s, run_stage rest seq .rows s, words⟩

private theorem row_source (seq : Sequence) :
    source seq .product ++ source seq .rows =
      (surface.drop (layout seq .product).offset).take 11 := by cases seq <;> rfl

attribute [local irreducible] Kernels.candidate in
theorem value_gradients_from_casts (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (grad : MemoryAs s (layout seq .upstream).result 262144 (fun _ => fp zero32))
    (values : MemoryAs s (layout seq .values).result 262144 (fun _ => fp zero32)) :
    ∃ t, Trace (backend rest) limits ((surface.drop (layout seq .product).offset).take 11) s t ∧
      zeroWritten seq .rows t := by
  have grad' : zeroWritten seq .upstream s := by cases seq <;> exact grad
  have values' : zeroWritten seq .values s := by cases seq <;> exact values
  obtain ⟨a, product, products⟩ := product_run rest seq s grad' values'
  obtain ⟨t, rows, result⟩ := row_run rest seq a products
  exact ⟨t, pin (product.concat rows) (row_source seq), result⟩

attribute [local irreducible] Kernels.candidate in
theorem value_gradients (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (grad : MemoryAs s "candidate_vmm_8" 524288 (fun _ => bf plus16))
    (values : MemoryAs s "candidate_vcat_9" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits ((surface.drop (layout seq .upstream).offset).take 21) s t ∧
      zeroWritten seq .rows t := by
  obtain ⟨a, ra, aw⟩ := upstream_run rest seq s grad
  obtain ⟨b, rb, bw⟩ := values_run rest seq a (preserve ra (by cases seq <;> decide +kernel) values)
  have saved := preserve rb (by cases seq <;> decide +kernel) aw
  obtain ⟨t, reduced, result⟩ := value_gradients_from_casts rest seq b
    (by cases seq <;> exact saved) (by cases seq <;> exact bw)
  exact ⟨t, pin (ra.concat (rb.concat reduced)) (prefix_source seq), result⟩

attribute [local irreducible] evaluate Kernels.candidate in
private theorem weighted_run (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (left : MemoryAs s (probabilityRegion seq) 1024 (fun _ => fp zero32))
    (right : zeroWritten seq .rows s) :
    ∃ t, Trace (backend rest) limits (source seq .weighted) s t ∧ zeroWritten seq .weighted t := by
  have words : zeroWritten seq .weighted (stageState rest seq .weighted s) := by
    apply weighted_word
    · cases seq <;> exact left
    · cases seq <;> exact right
  exact ⟨stageState rest seq .weighted s, run_stage rest seq .weighted s, words⟩

attribute [local irreducible] evaluate Kernels.candidate in
private theorem heads_run (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (left : zeroWritten seq .weighted s) :
    ∃ t, Trace (backend rest) limits (source seq .heads) s t ∧ zeroWritten seq .heads t := by
  have words : zeroWritten seq .heads (stageState rest seq .heads s) := by
    apply head_word
    · cases seq <;> decide
    · cases seq <;> exact left
  exact ⟨stageState rest seq .heads s, run_stage rest seq .heads s, words⟩

attribute [local irreducible] evaluate Kernels.candidate in
private theorem negate_run (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (left : zeroWritten seq .heads s) :
    ∃ t, Trace (backend rest) limits (source seq .negate) s t ∧
      MemoryAs t (layout seq .negate).result 8 (fun _ => fp zero32.neg) := by
  have words : MemoryAs (stageState rest seq .negate s) (layout seq .negate).result
      (layout seq .negate).extent (fun _ => fp zero32.neg) := by
    apply negated_word
    · cases seq <;> decide
    · cases seq <;> exact left
  exact ⟨stageState rest seq .negate s, run_stage rest seq .negate s, by cases seq <;> exact words⟩

attribute [local irreducible] Kernels.candidate in
theorem sink_gradients (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (sinkWeights : MemoryAs s (probabilityRegion seq) 1024 (fun _ => fp zero32))
    (valueGradients : zeroWritten seq .rows s) :
    ∃ t, Trace (backend rest) limits ((surface.drop (layout seq .weighted).offset).take 16) s t ∧
      MemoryAs t (layout seq .negate).result 8 (fun _ => fp zero32.neg) := by
  obtain ⟨a, ra, aw⟩ := weighted_run rest seq s sinkWeights valueGradients
  obtain ⟨b, rb, bw⟩ := heads_run rest seq a aw
  obtain ⟨t, rt, tw⟩ := negate_run rest seq b bw
  exact ⟨t, (suffix_source seq) ▸ ra.concat (rb.concat rt), tw⟩

#axiomsClean value_gradients
#axiomsClean value_gradients_from_casts
#axiomsClean sink_gradients

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateGradientReduction
