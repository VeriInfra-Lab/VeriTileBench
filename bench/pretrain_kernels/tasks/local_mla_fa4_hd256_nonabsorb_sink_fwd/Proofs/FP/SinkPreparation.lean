import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SourcePrefix
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation

open VeriTile Triton FP FP.Structural

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def scale (width : Nat) (scaled : RegionName) : ComputeKernel :=
  let parameter7_ptr : RegionName := "parameter7"
  triton {
    r16_z = tl.arange($(width))
    r16_value = (tl.load($(parameter7_ptr) + r16_z, dtype=tl.float32) * 0.5)
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(width)])
    tl.store($(scaled) + r16_z, r16_value)
  }

def narrow (width : Nat) (scaled result : RegionName) : ComputeKernel := triton {
  r17_z = tl.arange($(width))
  r17_value = tl.load($(scaled) + r17_z, dtype=tl.float32)
  r17_value = r17_value.to(tl.bfloat16)
  r17_value = tl.broadcast_to(r17_value, [$(width)])
  tl.store($(result) + r17_z, r17_value)
}

theorem original_source :
    (Kernels.original.surfaceBody.drop 80).take 10 =
      (scale 8 "vmul_7").surfaceBody ++ (narrow 8 "vmul_7" "vto_copy_14").surfaceBody := rfl

theorem candidate_source :
    (Kernels.candidate.surfaceBody.drop 80).take 10 =
      (scale 8 "candidate_vmul_7").surfaceBody ++
        (narrow 8 "candidate_vmul_7" "candidate_vto_copy_14").surfaceBody := rfl

attribute [local irreducible] TileShape.allIndices List.finRange

def runScale {α : Type} [Inhabited α] (M : Algebra α) (width : Nat)
    (scaled : RegionName) (s : State α) :
    {t : State α // run M (scale width scaled).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scale, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs,
    Region.cast, ComputeDType.eraseDType, store, ofFloat, toFloat]
  rfl

def runNarrow {α : Type} [Inhabited α] (M : Algebra α) (width : Nat)
    (scaled result : RegionName) (s : State α) :
    {t : State α // run M (narrow width scaled result).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [narrow, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, Option.bind, State.scatter_regs, Region.cast, ComputeDType.eraseDType, store,
    ofFloat, toFloat]
  rfl

theorem scale_safe {α : Type} [Inhabited α] (M : Algebra α) (width : Nat)
    (scaled : RegionName) (s : State α) (bounds : RegionName → Nat)
    (input : width ≤ bounds "parameter7") (output : width ≤ bounds scaled) :
    Safety.traceSafeList M bounds (scale width scaled).surfaceBody s := by
  simp [scale, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs,
    Region.cast, ComputeDType.eraseDType, store, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  exact ⟨fun i => i.isLt.trans_le input, fun i => i.isLt.trans_le output⟩

theorem narrow_safe {α : Type} [Inhabited α] (M : Algebra α) (width : Nat)
    (scaled result : RegionName) (s : State α) (bounds : RegionName → Nat)
    (input : width ≤ bounds scaled) (output : width ≤ bounds result) :
    Safety.traceSafeList M bounds (narrow width scaled result).surfaceBody s := by
  simp [narrow, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, Option.bind, State.scatter_regs, Region.cast, ComputeDType.eraseDType, store,
    ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute,
    Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  exact ⟨fun i => i.isLt.trans_le input, fun i => i.isLt.trans_le output⟩

theorem scale_frame {α : Type} [Inhabited α] (M : Algebra α) (width : Nat)
    (scaled : RegionName) (s : State α) (region : RegionName) (offset : Nat)
    (outside : region ≠ scaled ∨ width ≤ offset) :
    (runScale M width scaled s).val.mem region offset = s.mem region offset := by
  simp only [runScale]
  exact DenseRoundtrip.dense_frame width scaled _ _ region offset outside

theorem narrow_frame {α : Type} [Inhabited α] (M : Algebra α) (width : Nat)
    (scaled result : RegionName) (s : State α) (region : RegionName) (offset : Nat)
    (outside : region ≠ result ∨ width ≤ offset) :
    (runNarrow M width scaled result s).val.mem region offset = s.mem region offset := by
  simp only [runNarrow]
  exact DenseRoundtrip.dense_frame width result _ _ region offset outside

#axiomsClean original_source
#axiomsClean candidate_source
#axiomsClean scale_safe
#axiomsClean narrow_safe
#axiomsClean scale_frame
#axiomsClean narrow_frame

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation
