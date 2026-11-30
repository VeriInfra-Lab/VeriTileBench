import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.ForwardTemplates
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.ScratchBase

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7300000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] TileShape.allIndices

def selectedIndexAddress (z : Nat) :=
  ((z/8)%256)*4096+z%8

theorem selected_index_bound (z : Nat) : selectedIndexAddress z<1048576 := by
  have a := Nat.mod_lt (z/8) (by decide : 0<256)
  have b := Nat.mod_lt z (by decide : 0<8)
  unfold selectedIndexAddress
  omega

/-- Signed division in the embedded source truncates the quotient before the
remainder is cast back to a natural memory offset. -/
def signedRest (n : Int) :=
  n - 4096 * (if n < 0 then -( (-n)/4096) else n/4096)

theorem signedRest_upper (n : Int) : signedRest n<4096 := by
  unfold signedRest
  split <;> omega

def gatheredInputAddress (z : Nat) (picked : Int) :=
  (Int.ofNat (((z/8)%256)*4096) + signedRest picked).toNat

theorem gather_address_bound (z : Nat) (picked : Int) : gatheredInputAddress z picked<1048576 := by
  have row := Nat.mod_lt (z/8) (by decide : 0<256)
  have baseNat : ((z/8)%256)*4096 ≤ 1044480 := by omega
  have base : Int.ofNat (((z/8)%256)*4096) ≤ 1044480 := Int.ofNat_le.mpr baseNat
  have lane := signedRest_upper picked
  unfold gatheredInputAddress
  omega

def gatherSourceCell {α : Type} [Inhabited α] (d : Scratch) (s : State α) (z : Nat) : Cell α :=
  let pick := (s.mem d.sortedIndex (selectedIndexAddress z)).read .int
  s.mem "input0" (gatheredInputAddress z pick)

def gatherRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α) :
    {t : State α // run M (forwardGatherWidth n d).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [forwardGatherWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericEq,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem gather_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (input : 1048576≤b "input0") (index : 1048576≤b d.sortedIndex)
    (output : n≤b d.gathered) : Safety.traceSafeList M b (forwardGatherWidth n d).surfaceBody s := by
  simp [forwardGatherWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,natLt,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le output)
    | (intro i; exact (selected_index_bound i.val).trans_le index)
    | (intro i; simpa [gatheredInputAddress,signedRest,selectedIndexAddress,integralMod,integralFloorDiv] using
        (gather_address_bound i.val ((s.mem d.sortedIndex (selectedIndexAddress i.val)).read .int)).trans_le input)

theorem gather_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α) (i : Fin n) :
    (gatherRun n M d s).val.mem d.gathered i.val=
      Cell.mk .bf16 (M.cast none .bf16 .bf16 ((gatherSourceCell d s i.val).read .bf16)) := by
  simp only [gatherRun]
  rw [dense_at n d.gathered _ _ i.val i.isLt]
  simp [gatherSourceCell,gatheredInputAddress,signedRest,selectedIndexAddress,
    numeric,numericLt,natLt,bop,ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,
    integralMod,integralFloorDiv]

theorem gather_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.gathered) (n ≤ i)) :
    (gatherRun n M d s).val.mem r i=s.mem r i := by
  simp only [gatherRun]
  exact dense_frame n d.gathered _ _ r i outside

theorem gather_agree {α : Type} [Inhabited α] (n : Nat) (M : Algebra α)
    (a b : Scratch) (s t : State α)
    (inputs : Agree 1048576 s t "input0" "input0")
    (indices : Agree 1048576 s t a.sortedIndex b.sortedIndex) :
    Agree n (gatherRun n M a s).val (gatherRun n M b t).val a.gathered b.gathered := by
  intro i
  rw [gather_cell n M a s i,gather_cell n M b t i]
  congr 2
  unfold gatherSourceCell
  have eqIndex := indices ⟨selectedIndexAddress i.val,selected_index_bound i.val⟩
  simp only [Fin.val_mk,eqIndex]
  exact congrArg (Cell.read .bf16) (inputs ⟨_,gather_address_bound _ _⟩)

#axiomsClean signedRest_upper
#axiomsClean gather_safe
#axiomsClean gather_cell
#axiomsClean gather_agree
end
end VeriTile.Triton.FP.StableTopKScratch
