import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.NewMlaValueEndDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def newMlaValueEndDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (newMlaValueEndDotStoredWord (profile mla rest)
    (oracle rest 128 128 128 (newMlaValueEndDotInputA s cur) (newMlaValueEndDotInputB s cur)) i)

theorem newMlaValueEndDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaValueEndDotReady s cur) :
    (newMlaValueEndDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r6_left"=s.regs .bf16 [128,128] "r6_left" := by
  simp [newMlaValueEndDotLoadBRun,State.setReg]

attribute [local irreducible] newMlaValueEndDotPublish newMlaValueEndDotLoadARun newMlaValueEndDotLoadBRun

theorem newMlaValueEndDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r6_row" "r6_col" "r6_lane" s)
    (reads : ∀ region : RegionName, region ≠ "candidate_vbmm_1" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 131072≤bnd "candidate_vto_copy_1") (right : 131072≤bnd "input2")
    (output : 131072≤bnd "candidate_vbmm_1") :
    let M := profile mla rest
    ∃ t, Trace M bnd newMlaValueEndDotLoop (s.setReg "r6_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r6_row" "r6_col" "r6_lane" t ∧
      GroupFrame "candidate_vbmm_1" cur (cur+1) s t ∧
      ∀ i, t.mem "candidate_vbmm_1" (dotOffset cur i)=newMlaValueEndDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r6_group" .nat [] (fun _=>cur)
  have h : NewMlaValueEndDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := newMlaValueEndDotLoadARun M active cur h
  have ha : NewMlaValueEndDotReady a.val cur := newMlaValueEndDotLoadA_ready M active cur h
  let b := newMlaValueEndDotLoadBRun M a.val cur ha
  have hb : NewMlaValueEndDotReady b.val cur := newMlaValueEndDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := newMlaValueEndDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (newMlaValueEndDotLoadB_mem M a.val cur ha).trans aMem
  let xs := newMlaValueEndDotInputA start cur
  let ys := newMlaValueEndDotInputB start cur
  have oldX : newMlaValueEndDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "candidate_vto_copy_1" (by decide) _
  have oldY : newMlaValueEndDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input2" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r6_left"=some xs := by
    rw [newMlaValueEndDot_keeps_left M a.val cur ha,newMlaValueEndDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r6_right"=some ys := by
    rw [newMlaValueEndDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := newMlaValueEndDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd newMlaValueEndDotLoadA active a.val :=
    ⟨a.property,newMlaValueEndDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd newMlaValueEndDotLoadB a.val b.val :=
    ⟨b.property,newMlaValueEndDotLoadB_safe M a.val cur ha bnd right⟩
  have publish : Trace M bnd newMlaValueEndDotCompute b.val f.val :=
    ⟨f.property,newMlaValueEndDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,newMlaValueEndDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    newMlaValueEndDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [newMlaValueEndDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (newMlaValueEndDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem newMlaValueEndDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 131072≤bounds "candidate_vto_copy_1") (right : 131072≤bounds "input2") (dest : 131072≤bounds "candidate_vbmm_1") :
    ∃ t, Trace (profile mla rest) bounds newMlaValueEndDot.surfaceBody s t ∧
      GroupFrame "candidate_vbmm_1" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "candidate_vbmm_1" (dotOffset g i)=newMlaValueEndDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := newMlaValueEndDotPrepare M s
  have headTrace : Trace M bounds newMlaValueEndDotHead s head.val :=
    ⟨head.property,newMlaValueEndDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r6_row" "r6_col" "r6_lane" t ∧
    ∀ region : RegionName, region ≠ "candidate_vbmm_1" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨newMlaValueEndDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M newMlaValueEndDotLoop (z.setReg "r6_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds newMlaValueEndDotLoop (z.setReg "r6_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "candidate_vbmm_1" cur (cur+1) z u ∧
        ∀ i, u.mem "candidate_vbmm_1" (dotOffset cur i)=newMlaValueEndDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      newMlaValueEndDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r6_group" newMlaValueEndDotLoop 8
    "candidate_vbmm_1" (newMlaValueEndDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [newMlaValueEndDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean newMlaValueEndDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
