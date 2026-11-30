import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.NewValueEndDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def newValueEndDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (newValueEndDotStoredWord (profile mla rest)
    (oracle rest 128 128 128 (newValueEndDotInputA s cur) (newValueEndDotInputB s cur)) i)

theorem newValueEndDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewValueEndDotReady s cur) :
    (newValueEndDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r6_left"=s.regs .bf16 [128,128] "r6_left" := by
  simp [newValueEndDotLoadBRun,State.setReg]

attribute [local irreducible] newValueEndDotPublish newValueEndDotLoadARun newValueEndDotLoadBRun

theorem newValueEndDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r6_row" "r6_col" "r6_lane" s)
    (reads : ∀ region : RegionName, region ≠ "candidate_vbmm_1" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<32) (left : 524288≤bnd "candidate_vto_copy_1") (right : 524288≤bnd "input2")
    (output : 524288≤bnd "candidate_vbmm_1") :
    let M := profile mla rest
    ∃ t, Trace M bnd newValueEndDotLoop (s.setReg "r6_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r6_row" "r6_col" "r6_lane" t ∧
      GroupFrame "candidate_vbmm_1" cur (cur+1) s t ∧
      ∀ i, t.mem "candidate_vbmm_1" (dotOffset cur i)=newValueEndDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r6_group" .nat [] (fun _=>cur)
  have h : NewValueEndDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := newValueEndDotLoadARun M active cur h
  have ha : NewValueEndDotReady a.val cur := newValueEndDotLoadA_ready M active cur h
  let b := newValueEndDotLoadBRun M a.val cur ha
  have hb : NewValueEndDotReady b.val cur := newValueEndDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := newValueEndDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (newValueEndDotLoadB_mem M a.val cur ha).trans aMem
  let xs := newValueEndDotInputA start cur
  let ys := newValueEndDotInputB start cur
  have oldX : newValueEndDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "candidate_vto_copy_1" (by decide) _
  have oldY : newValueEndDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input2" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r6_left"=some xs := by
    rw [newValueEndDot_keeps_left M a.val cur ha,newValueEndDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r6_right"=some ys := by
    rw [newValueEndDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := newValueEndDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd newValueEndDotLoadA active a.val :=
    ⟨a.property,newValueEndDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd newValueEndDotLoadB a.val b.val :=
    ⟨b.property,newValueEndDotLoadB_safe M a.val cur ha bnd right⟩
  have publish : Trace M bnd newValueEndDotCompute b.val f.val :=
    ⟨f.property,newValueEndDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,newValueEndDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    newValueEndDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [newValueEndDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (newValueEndDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem newValueEndDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 524288≤bounds "candidate_vto_copy_1") (right : 524288≤bounds "input2") (dest : 524288≤bounds "candidate_vbmm_1") :
    ∃ t, Trace (profile mla rest) bounds newValueEndDot.surfaceBody s t ∧
      GroupFrame "candidate_vbmm_1" 0 32 s t ∧
      ∀ g, g < 32 → ∀ i, t.mem "candidate_vbmm_1" (dotOffset g i)=newValueEndDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := newValueEndDotPrepare M s
  have headTrace : Trace M bounds newValueEndDotHead s head.val :=
    ⟨head.property,newValueEndDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r6_row" "r6_col" "r6_lane" t ∧
    ∀ region : RegionName, region ≠ "candidate_vbmm_1" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨newValueEndDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<32) (inv : invariant z) :
      ∃ u, run M newValueEndDotLoop (z.setReg "r6_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds newValueEndDotLoop (z.setReg "r6_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "candidate_vbmm_1" cur (cur+1) z u ∧
        ∀ i, u.mem "candidate_vbmm_1" (dotOffset cur i)=newValueEndDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      newValueEndDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r6_group" newValueEndDotLoop 32
    "candidate_vbmm_1" (newValueEndDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [newValueEndDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean newValueEndDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
