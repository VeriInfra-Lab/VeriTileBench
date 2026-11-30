import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.NewForwardEndDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def newForwardEndDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (newForwardEndDotStoredWord (profile mla rest)
    (oracle rest 128 128 128 (newForwardEndDotInputA s cur) (newForwardEndDotInputB s cur)) i)

theorem newForwardEndDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardEndDotReady s cur) :
    (newForwardEndDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r6_left"=s.regs .bf16 [128,128] "r6_left" := by
  simp [newForwardEndDotLoadBRun,State.setReg]

attribute [local irreducible] newForwardEndDotPublish newForwardEndDotLoadARun newForwardEndDotLoadBRun

theorem newForwardEndDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r6_row" "r6_col" "r6_lane" s)
    (reads : ∀ region : RegionName, region ≠ "candidate_vbmm" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<32) (left : 524288≤bnd "candidate_vto_copy_1") (right : 262144≤bnd "input2")
    (output : 524288≤bnd "candidate_vbmm") :
    let M := profile mla rest
    ∃ t, Trace M bnd newForwardEndDotLoop (s.setReg "r6_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r6_row" "r6_col" "r6_lane" t ∧
      GroupFrame "candidate_vbmm" cur (cur+1) s t ∧
      ∀ i, t.mem "candidate_vbmm" (dotOffset cur i)=newForwardEndDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r6_group" .nat [] (fun _=>cur)
  have h : NewForwardEndDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := newForwardEndDotLoadARun M active cur h
  have ha : NewForwardEndDotReady a.val cur := newForwardEndDotLoadA_ready M active cur h
  let b := newForwardEndDotLoadBRun M a.val cur ha
  have hb : NewForwardEndDotReady b.val cur := newForwardEndDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := newForwardEndDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (newForwardEndDotLoadB_mem M a.val cur ha).trans aMem
  let xs := newForwardEndDotInputA start cur
  let ys := newForwardEndDotInputB start cur
  have oldX : newForwardEndDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "candidate_vto_copy_1" (by decide) _
  have oldY : newForwardEndDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input2" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r6_left"=some xs := by
    rw [newForwardEndDot_keeps_left M a.val cur ha,newForwardEndDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r6_right"=some ys := by
    rw [newForwardEndDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := newForwardEndDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd newForwardEndDotLoadA active a.val :=
    ⟨a.property,newForwardEndDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd newForwardEndDotLoadB a.val b.val :=
    ⟨b.property,newForwardEndDotLoadB_safe M a.val cur ha bnd right inside⟩
  have publish : Trace M bnd newForwardEndDotCompute b.val f.val :=
    ⟨f.property,newForwardEndDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,newForwardEndDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    newForwardEndDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [newForwardEndDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (newForwardEndDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem newForwardEndDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 524288≤bounds "candidate_vto_copy_1") (right : 262144≤bounds "input2") (dest : 524288≤bounds "candidate_vbmm") :
    ∃ t, Trace (profile mla rest) bounds newForwardEndDot.surfaceBody s t ∧
      GroupFrame "candidate_vbmm" 0 32 s t ∧
      ∀ g, g < 32 → ∀ i, t.mem "candidate_vbmm" (dotOffset g i)=newForwardEndDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := newForwardEndDotPrepare M s
  have headTrace : Trace M bounds newForwardEndDotHead s head.val :=
    ⟨head.property,newForwardEndDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r6_row" "r6_col" "r6_lane" t ∧
    ∀ region : RegionName, region ≠ "candidate_vbmm" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨newForwardEndDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<32) (inv : invariant z) :
      ∃ u, run M newForwardEndDotLoop (z.setReg "r6_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds newForwardEndDotLoop (z.setReg "r6_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "candidate_vbmm" cur (cur+1) z u ∧
        ∀ i, u.mem "candidate_vbmm" (dotOffset cur i)=newForwardEndDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      newForwardEndDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r6_group" newForwardEndDotLoop 32
    "candidate_vbmm" (newForwardEndDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [newForwardEndDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean newForwardEndDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
