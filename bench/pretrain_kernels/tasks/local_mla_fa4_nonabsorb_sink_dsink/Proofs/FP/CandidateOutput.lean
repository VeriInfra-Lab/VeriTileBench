import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkSource
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.CandidateOutput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 15000000

private abbrev surface := Kernels.candidate.surfaceBody
private abbrev limits := WitnessInput.bounds

private inductive Stage where
  | add | store

private def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let candidate_vto_copy_32_ptr : RegionName := "candidate_vto_copy_32"
  let candidate_vto_copy_34_ptr : RegionName := "candidate_vto_copy_34"
  let candidate_vadd_8_ptr : RegionName := "candidate_vadd_8"
  let out_ptr : RegionName := "out"
  match stage with
  | .add => triton {
      r90_z = tl.arange($(rows))
      r90_value = (tl.load($(candidate_vto_copy_32_ptr) + r90_z, dtype=tl.bfloat16) + tl.load($(candidate_vto_copy_34_ptr) + r90_z, dtype=tl.bfloat16))
      r90_value = r90_value.to(tl.bfloat16)
      r90_value = tl.broadcast_to(r90_value, [$(rows)])
      tl.store($(candidate_vadd_8_ptr) + r90_z, r90_value)
    }
  | .store => triton {
      z = tl.arange($(rows))
      value = tl.load($(candidate_vadd_8_ptr) + z, dtype=tl.bfloat16)
      value = tl.broadcast_to(value, [$(rows)])
      tl.store($(out_ptr) + z, value)
    }

private theorem source :
    (code 8 .add).surfaceBody ++ (code 8 .store).surfaceBody = surface.drop 476 := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) :
    {t : State Word // run (model rest) (code rows stage).surfaceBody s = some t} := by
  cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
       Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs]
     try rfl)

private def leftRegion : Stage → RegionName
  | .add => "candidate_vto_copy_32"
  | .store => "candidate_vadd_8"

private def outputRegion : Stage → RegionName
  | .add => "candidate_vadd_8"
  | .store => "out"

private theorem safe (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word)
    (left : rows ≤ limits (leftRegion stage)) (right : stage = .add → rows ≤ limits "candidate_vto_copy_34")
    (out : rows ≤ limits (outputRegion stage)) :
    Safety.traceSafeList (model rest) limits (code rows stage).surfaceBody s := by
  cases stage <;> simp only [leftRegion, outputRegion] at left out
  all_goals
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
      Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    first | exact i.isLt.trans_le left | exact i.isLt.trans_le (right rfl) | exact i.isLt.trans_le out

private abbrev Zero (s : State Word) (r : RegionName) := MemoryAs s r 8 (fun _ => bf plus16)

private theorem add_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : rows ≤ 8)
    (left : Zero s "candidate_vto_copy_32") (right : Zero s "candidate_vto_copy_34") :
    MemoryAs (evaluate rest rows .add s).val "candidate_vadd_8" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_8" _ _ i live,
    left i (live.trans_le fits), right i (live.trans_le fits), read_bf]
  exact congrArg bf (by decide +kernel : FP.add .ieeeValue plus16 plus16 = plus16)

private theorem store_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : rows ≤ 8)
    (input : Zero s "candidate_vadd_8") :
    MemoryAs (evaluate rest rows .store s).val "out" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "out" _ _ i live, input i (live.trans_le fits), read_bf]
  rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (left : Zero s "candidate_vto_copy_32")
    (right : Zero s "candidate_vto_copy_34") :
    ∃ t, Trace (model rest) limits (surface.drop 476) s t ∧ t.mem "out" 0 = bf plus16 := by
  let a := evaluate rest 8 .add s
  let t := evaluate rest 8 .store a.val
  have addRun : Trace (model rest) limits (code 8 .add).surfaceBody s a.val :=
    ⟨a.property, safe rest 8 .add s (by decide +kernel) (fun _ => by decide +kernel) (by decide +kernel)⟩
  have storeRun : Trace (model rest) limits (code 8 .store).surfaceBody a.val t.val :=
    ⟨t.property, safe rest 8 .store a.val (by decide +kernel) (by intro impossible; cases impossible)
      (by decide +kernel)⟩
  have output := store_zero rest 8 a.val (Nat.le_refl _) (add_zero rest 8 s (Nat.le_refl _) left right)
  exact ⟨t.val, pin (addRun.concat storeRun) source, output 0 (by decide)⟩

#axiomsClean source
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.CandidateOutput
