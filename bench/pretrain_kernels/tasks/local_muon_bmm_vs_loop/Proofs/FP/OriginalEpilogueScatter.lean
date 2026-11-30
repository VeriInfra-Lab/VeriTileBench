import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.Publish
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter

open VeriTile Triton FP FP.Structural FP.PointwiseScratch
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

def source (width : Nat) (stem : String) (group : Fin 4)
    (old slice output : RegionName) : ComputeKernel :=
  muon_register_template ["r22_z" => stem ++ "_z", "r22_value" => stem ++ "_value"]
  (triton {
    r22_z = tl.arange($(width))
    r22_value = tl.where((((r22_z / $(32768)) % $(4)) == $(group.val)), tl.load($(slice) + ((((r22_z / $(128)) % $(256)) * $(128)) + (r22_z % $(128))), dtype=tl.bfloat16), tl.load($(old) + ((((r22_z / $(32768)) % $(4)) * $(32768)) + (((r22_z / $(128)) % $(256)) * $(128)) + (r22_z % $(128))), dtype=tl.bfloat16))
    r22_value = r22_value.to(tl.bfloat16)
    r22_value = tl.broadcast_to(r22_value, [$(width)])
    tl.store($(output) + r22_z, r22_value)
  })

def previous : Fin 4 → RegionName
  | 0 => "parameter0"
  | 1 => "vselect_scatter_2"
  | 2 => "vselect_scatter_5"
  | 3 => "vselect_scatter_8"

def scaled : Fin 4 → RegionName
  | 0 => "vmul"
  | 1 => "vmul_1"
  | 2 => "vmul_2"
  | 3 => "vmul_3"

def mixed : Fin 4 → RegionName
  | 0 => "vselect_scatter_1"
  | 1 => "vselect_scatter_4"
  | 2 => "vselect_scatter_7"
  | 3 => "vselect_scatter_10"

def updated : Fin 4 → RegionName
  | 0 => "vadd"
  | 1 => "vadd_1"
  | 2 => "vadd_2"
  | 3 => "vadd_3"

def result : Fin 4 → RegionName
  | 0 => "vselect_scatter_2"
  | 1 => "vselect_scatter_5"
  | 2 => "vselect_scatter_8"
  | 3 => "vselect_scatter_11"

theorem scaled_exact (g : Fin 4) :
    (source 131072 ("r" ++ toString (g.val * 25 + 22)) g (previous g) (scaled g)
      (mixed g)).surfaceBody = StageSources.originalStages[g.val * 25 + 22]! := by
  fin_cases g <;> rfl

theorem updated_exact (g : Fin 4) :
    (source 131072 ("r" ++ toString (g.val * 25 + 24)) g (mixed g) (updated g)
      (result g)).surfaceBody = StageSources.originalStages[g.val * 25 + 24]! := by
  fin_cases g <;> rfl

attribute [local irreducible] List.finRange

def execute (M : Algebra Carrier) (width : Nat) (stem : String) (g : Fin 4)
    (old slice output : RegionName) (s : State Carrier) :
    {t : State Carrier // run M (source width stem g old slice output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [source,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,
    State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply,numericEq]
  rfl

theorem safe (M : Algebra Carrier) (width : Nat) (stem : String) (g : Fin 4)
    (old slice output : RegionName) (s : State Carrier) (bounds : RegionName → Nat)
    (widthFits : width ≤ 131072) (oldFits : 131072 ≤ bounds old)
    (sliceFits : 32768 ≤ bounds slice) (outputFits : width ≤ bounds output) :
    Safety.traceSafeList M bounds (source width stem g old slice output).surfaceBody s := by
  simp [source,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,
    State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply,numericEq,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have inside := i.isLt.trans_le widthFits
    first
    | exact i.isLt.trans_le outputFits
    | exact Nat.lt_of_lt_of_le (by omega) sliceFits
    | exact Nat.lt_of_lt_of_le (by omega) oldFits

theorem frame (M : Algebra Carrier) (width : Nat) (stem : String) (g : Fin 4)
    (old slice output : RegionName) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ width ≤ i) :
    (execute M width stem g old slice output s).val.mem r i = s.mem r i := by
  simp only [execute]
  exact FP.DenseRoundtrip.dense_frame width output _ _ r i outside

theorem word_at (M : Algebra Carrier) (width : Nat) (stem : String) (g : Fin 4)
    (old slice output : RegionName) (s : State Carrier) (i : Fin width)
    (widthFits : width ≤ 131072)
    (copyCast : ∀ (p : Option ComputeDType) (x : Carrier), M.cast p .bf16 .bf16 x = x) :
    (execute M width stem g old slice output s).val.mem output i.val =
      Cell.mk .bf16 (if i.val / 32768 = g.val then (s.mem slice (i.val % 32768)).read .bf16
        else (s.mem old i.val).read .bf16) := by
  have bound := i.isLt.trans_le widthFits
  have group : i.val / 32768 % 4 = i.val / 32768 := by omega
  have lane : i.val / 128 % 256 * 128 + i.val % 128 = i.val % 32768 := by omega
  have original := Publish.address ⟨i.val,bound⟩
  simp only [execute]
  rw [dense_at width output _ _ i.val i.isLt]
  dsimp only at original ⊢
  rw [group] at original
  simp [original, group, lane, copyCast]

#axiomsClean scaled_exact
#axiomsClean updated_exact
#axiomsClean execute
#axiomsClean safe
#axiomsClean frame
#axiomsClean word_at

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter
