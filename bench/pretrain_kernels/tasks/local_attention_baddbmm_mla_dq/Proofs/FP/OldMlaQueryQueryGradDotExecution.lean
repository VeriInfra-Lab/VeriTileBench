import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.OldMlaQueryQueryGradDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.TiledDot
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def oldMlaQueryQueryGradDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,192]) : Cell Carrier :=
  Cell.mk .bf16 (oldMlaQueryQueryGradDotStoredWord (profile mla rest)
    (oracle rest 128 128 192 (oldMlaQueryQueryGradDotInputA s cur) (oldMlaQueryQueryGradDotInputB s cur)) i)

theorem oldMlaQueryQueryGradDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaQueryQueryGradDotReady s cur) :
    (oldMlaQueryQueryGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r12_left"=s.regs .bf16 [128,128] "r12_left" := by
  simp [oldMlaQueryQueryGradDotLoadBRun,State.setReg]

attribute [local irreducible] oldMlaQueryQueryGradDotPublish oldMlaQueryQueryGradDotLoadARun oldMlaQueryQueryGradDotLoadBRun

theorem oldMlaQueryQueryGradDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : TiledDot.Axes 128 192 128 "r12_row" "r12_col" "r12_lane" s)
    (reads : ∀ region : RegionName, region ≠ "vbmm_3" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 131072≤bnd "vmul_1") (right : 196608≤bnd "input1")
    (output : 196608≤bnd "vbmm_3") :
    let M := profile mla rest
    ∃ t, Trace M bnd oldMlaQueryQueryGradDotLoop (s.setReg "r12_group" .nat [] (fun _=>cur)) t ∧
      TiledDot.Axes 128 192 128 "r12_row" "r12_col" "r12_lane" t ∧
      TiledDot.GroupFrame [128,192] "vbmm_3" cur (cur+1) s t ∧
      ∀ i, t.mem "vbmm_3" (TiledDot.offset [128,192] cur i)=oldMlaQueryQueryGradDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r12_group" .nat [] (fun _=>cur)
  have h : OldMlaQueryQueryGradDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := oldMlaQueryQueryGradDotLoadARun M active cur h
  have ha : OldMlaQueryQueryGradDotReady a.val cur := oldMlaQueryQueryGradDotLoadA_ready M active cur h
  let b := oldMlaQueryQueryGradDotLoadBRun M a.val cur ha
  have hb : OldMlaQueryQueryGradDotReady b.val cur := oldMlaQueryQueryGradDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := oldMlaQueryQueryGradDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (oldMlaQueryQueryGradDotLoadB_mem M a.val cur ha).trans aMem
  let xs := oldMlaQueryQueryGradDotInputA start cur
  let ys := oldMlaQueryQueryGradDotInputB start cur
  have oldX : oldMlaQueryQueryGradDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "vmul_1" (by decide) _
  have oldY : oldMlaQueryQueryGradDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input1" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r12_left"=some xs := by
    rw [oldMlaQueryQueryGradDot_keeps_left M a.val cur ha,oldMlaQueryQueryGradDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,192] "r12_right"=some ys := by
    rw [oldMlaQueryQueryGradDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 192 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := oldMlaQueryQueryGradDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd oldMlaQueryQueryGradDotLoadA active a.val :=
    ⟨a.property,oldMlaQueryQueryGradDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd oldMlaQueryQueryGradDotLoadB a.val b.val :=
    ⟨b.property,oldMlaQueryQueryGradDotLoadB_safe M a.val cur ha bnd right⟩
  have publish : Trace M bnd oldMlaQueryQueryGradDotCompute b.val f.val :=
    ⟨f.property,oldMlaQueryQueryGradDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,oldMlaQueryQueryGradDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    oldMlaQueryQueryGradDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [oldMlaQueryQueryGradDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (oldMlaQueryQueryGradDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem oldMlaQueryQueryGradDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 131072≤bounds "vmul_1") (right : 196608≤bounds "input1") (dest : 196608≤bounds "vbmm_3") :
    ∃ t, Trace (profile mla rest) bounds oldMlaQueryQueryGradDot.surfaceBody s t ∧
      TiledDot.GroupFrame [128,192] "vbmm_3" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "vbmm_3" (TiledDot.offset [128,192] g i)=oldMlaQueryQueryGradDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := oldMlaQueryQueryGradDotPrepare M s
  have headTrace : Trace M bounds oldMlaQueryQueryGradDotHead s head.val :=
    ⟨head.property,oldMlaQueryQueryGradDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    TiledDot.Axes 128 192 128 "r12_row" "r12_col" "r12_lane" t ∧
    ∀ region : RegionName, region ≠ "vbmm_3" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨oldMlaQueryQueryGradDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M oldMlaQueryQueryGradDotLoop (z.setReg "r12_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds oldMlaQueryQueryGradDotLoop (z.setReg "r12_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ TiledDot.GroupFrame [128,192] "vbmm_3" cur (cur+1) z u ∧
        ∀ i, u.mem "vbmm_3" (TiledDot.offset [128,192] cur i)=oldMlaQueryQueryGradDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      oldMlaQueryQueryGradDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := TiledDot.group_range [128,192] M bounds "r12_group" oldMlaQueryQueryGradDotLoop 8
    "vbmm_3" (oldMlaQueryQueryGradDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [oldMlaQueryQueryGradDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean oldMlaQueryQueryGradDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
