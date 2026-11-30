import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyKeyGradDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.TiledDot
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def oldMlaKeyKeyGradDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [192,128]) : Cell Carrier :=
  Cell.mk .bf16 (oldMlaKeyKeyGradDotStoredWord (profile mla rest)
    (oracle rest 192 128 128 (oldMlaKeyKeyGradDotInputA s cur) (oldMlaKeyKeyGradDotInputB s cur)) i)

theorem oldMlaKeyKeyGradDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyKeyGradDotReady s cur) :
    (oldMlaKeyKeyGradDotLoadBRun M s cur h).val.regs .bf16 [192,128] "r12_left"=s.regs .bf16 [192,128] "r12_left" := by
  simp [oldMlaKeyKeyGradDotLoadBRun,State.setReg]

attribute [local irreducible] oldMlaKeyKeyGradDotPublish oldMlaKeyKeyGradDotLoadARun oldMlaKeyKeyGradDotLoadBRun

theorem oldMlaKeyKeyGradDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : TiledDot.Axes 192 128 128 "r12_row" "r12_col" "r12_lane" s)
    (reads : ∀ region : RegionName, region ≠ "vbmm_3" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 196608≤bnd "input0") (right : 131072≤bnd "vmul_1")
    (output : 196608≤bnd "vbmm_3") :
    let M := profile mla rest
    ∃ t, Trace M bnd oldMlaKeyKeyGradDotLoop (s.setReg "r12_group" .nat [] (fun _=>cur)) t ∧
      TiledDot.Axes 192 128 128 "r12_row" "r12_col" "r12_lane" t ∧
      TiledDot.GroupFrame [192,128] "vbmm_3" cur (cur+1) s t ∧
      ∀ i, t.mem "vbmm_3" (TiledDot.offset [192,128] cur i)=oldMlaKeyKeyGradDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r12_group" .nat [] (fun _=>cur)
  have h : OldMlaKeyKeyGradDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := oldMlaKeyKeyGradDotLoadARun M active cur h
  have ha : OldMlaKeyKeyGradDotReady a.val cur := oldMlaKeyKeyGradDotLoadA_ready M active cur h
  let b := oldMlaKeyKeyGradDotLoadBRun M a.val cur ha
  have hb : OldMlaKeyKeyGradDotReady b.val cur := oldMlaKeyKeyGradDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := oldMlaKeyKeyGradDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (oldMlaKeyKeyGradDotLoadB_mem M a.val cur ha).trans aMem
  let xs := oldMlaKeyKeyGradDotInputA start cur
  let ys := oldMlaKeyKeyGradDotInputB start cur
  have oldX : oldMlaKeyKeyGradDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "input0" (by decide) _
  have oldY : oldMlaKeyKeyGradDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "vmul_1" (by decide) _
  have lx : b.val.regs .bf16 [192,128] "r12_left"=some xs := by
    rw [oldMlaKeyKeyGradDot_keeps_left M a.val cur ha,oldMlaKeyKeyGradDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r12_right"=some ys := by
    rw [oldMlaKeyKeyGradDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 192 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := oldMlaKeyKeyGradDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd oldMlaKeyKeyGradDotLoadA active a.val :=
    ⟨a.property,oldMlaKeyKeyGradDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd oldMlaKeyKeyGradDotLoadB a.val b.val :=
    ⟨b.property,oldMlaKeyKeyGradDotLoadB_safe M a.val cur ha bnd right⟩
  have publish : Trace M bnd oldMlaKeyKeyGradDotCompute b.val f.val :=
    ⟨f.property,oldMlaKeyKeyGradDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,oldMlaKeyKeyGradDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    oldMlaKeyKeyGradDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [oldMlaKeyKeyGradDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (oldMlaKeyKeyGradDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem oldMlaKeyKeyGradDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 196608≤bounds "input0") (right : 131072≤bounds "vmul_1") (dest : 196608≤bounds "vbmm_3") :
    ∃ t, Trace (profile mla rest) bounds oldMlaKeyKeyGradDot.surfaceBody s t ∧
      TiledDot.GroupFrame [192,128] "vbmm_3" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "vbmm_3" (TiledDot.offset [192,128] g i)=oldMlaKeyKeyGradDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := oldMlaKeyKeyGradDotPrepare M s
  have headTrace : Trace M bounds oldMlaKeyKeyGradDotHead s head.val :=
    ⟨head.property,oldMlaKeyKeyGradDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    TiledDot.Axes 192 128 128 "r12_row" "r12_col" "r12_lane" t ∧
    ∀ region : RegionName, region ≠ "vbmm_3" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨oldMlaKeyKeyGradDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M oldMlaKeyKeyGradDotLoop (z.setReg "r12_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds oldMlaKeyKeyGradDotLoop (z.setReg "r12_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ TiledDot.GroupFrame [192,128] "vbmm_3" cur (cur+1) z u ∧
        ∀ i, u.mem "vbmm_3" (TiledDot.offset [192,128] cur i)=oldMlaKeyKeyGradDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      oldMlaKeyKeyGradDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := TiledDot.group_range [192,128] M bounds "r12_group" oldMlaKeyKeyGradDotLoop 8
    "vbmm_3" (oldMlaKeyKeyGradDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [oldMlaKeyKeyGradDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean oldMlaKeyKeyGradDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
