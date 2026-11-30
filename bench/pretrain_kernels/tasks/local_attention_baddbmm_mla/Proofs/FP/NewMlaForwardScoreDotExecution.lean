import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.NewMlaForwardScoreDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def newMlaForwardScoreDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (newMlaForwardScoreDotStoredWord (profile mla rest)
    (oracle rest 128 192 128 (newMlaForwardScoreDotInputA s cur) (newMlaForwardScoreDotInputB s cur)) i)

theorem newMlaForwardScoreDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardScoreDotReady s cur) :
    (newMlaForwardScoreDotLoadBRun M s cur h).val.regs .bf16 [128,192] "r0_left"=s.regs .bf16 [128,192] "r0_left" := by
  simp [newMlaForwardScoreDotLoadBRun,State.setReg]

attribute [local irreducible] newMlaForwardScoreDotPublish newMlaForwardScoreDotLoadARun newMlaForwardScoreDotLoadBRun

theorem newMlaForwardScoreDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 192 "r0_row" "r0_col" "r0_lane" s)
    (reads : ∀ region : RegionName, region ≠ "candidate_vbaddbmm" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 196608≤bnd "input0") (right : 196608≤bnd "input1")
    (output : 131072≤bnd "candidate_vbaddbmm") :
    let M := profile mla rest
    ∃ t, Trace M bnd newMlaForwardScoreDotLoop (s.setReg "r0_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 192 "r0_row" "r0_col" "r0_lane" t ∧
      GroupFrame "candidate_vbaddbmm" cur (cur+1) s t ∧
      ∀ i, t.mem "candidate_vbaddbmm" (dotOffset cur i)=newMlaForwardScoreDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r0_group" .nat [] (fun _=>cur)
  have h : NewMlaForwardScoreDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := newMlaForwardScoreDotLoadARun M active cur h
  have ha : NewMlaForwardScoreDotReady a.val cur := newMlaForwardScoreDotLoadA_ready M active cur h
  let b := newMlaForwardScoreDotLoadBRun M a.val cur ha
  have hb : NewMlaForwardScoreDotReady b.val cur := newMlaForwardScoreDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := newMlaForwardScoreDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (newMlaForwardScoreDotLoadB_mem M a.val cur ha).trans aMem
  let xs := newMlaForwardScoreDotInputA start cur
  let ys := newMlaForwardScoreDotInputB start cur
  have oldX : newMlaForwardScoreDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "input0" (by decide) _
  have oldY : newMlaForwardScoreDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input1" (by decide) _
  have lx : b.val.regs .bf16 [128,192] "r0_left"=some xs := by
    rw [newMlaForwardScoreDot_keeps_left M a.val cur ha,newMlaForwardScoreDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [192,128] "r0_right"=some ys := by
    rw [newMlaForwardScoreDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 192 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := newMlaForwardScoreDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd newMlaForwardScoreDotLoadA active a.val :=
    ⟨a.property,newMlaForwardScoreDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd newMlaForwardScoreDotLoadB a.val b.val :=
    ⟨b.property,newMlaForwardScoreDotLoadB_safe M a.val cur ha bnd right inside⟩
  have publish : Trace M bnd newMlaForwardScoreDotCompute b.val f.val :=
    ⟨f.property,newMlaForwardScoreDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,newMlaForwardScoreDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    newMlaForwardScoreDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [newMlaForwardScoreDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (newMlaForwardScoreDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem newMlaForwardScoreDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 196608≤bounds "input0") (right : 196608≤bounds "input1") (dest : 131072≤bounds "candidate_vbaddbmm") :
    ∃ t, Trace (profile mla rest) bounds newMlaForwardScoreDot.surfaceBody s t ∧
      GroupFrame "candidate_vbaddbmm" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "candidate_vbaddbmm" (dotOffset g i)=newMlaForwardScoreDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := newMlaForwardScoreDotPrepare M s
  have headTrace : Trace M bounds newMlaForwardScoreDotHead s head.val :=
    ⟨head.property,newMlaForwardScoreDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 192 "r0_row" "r0_col" "r0_lane" t ∧
    ∀ region : RegionName, region ≠ "candidate_vbaddbmm" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨newMlaForwardScoreDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M newMlaForwardScoreDotLoop (z.setReg "r0_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds newMlaForwardScoreDotLoop (z.setReg "r0_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "candidate_vbaddbmm" cur (cur+1) z u ∧
        ∀ i, u.mem "candidate_vbaddbmm" (dotOffset cur i)=newMlaForwardScoreDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      newMlaForwardScoreDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r0_group" newMlaForwardScoreDotLoop 8
    "candidate_vbaddbmm" (newMlaForwardScoreDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [newMlaForwardScoreDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean newMlaForwardScoreDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
