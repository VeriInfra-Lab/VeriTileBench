import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyScoreGradDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def newMlaKeyScoreGradDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (newMlaKeyScoreGradDotStoredWord (profile mla rest)
    (oracle rest 128 128 128 (newMlaKeyScoreGradDotInputA s cur) (newMlaKeyScoreGradDotInputB s cur)) i)

theorem newMlaKeyScoreGradDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyScoreGradDotReady s cur) :
    (newMlaKeyScoreGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r5_left"=s.regs .bf16 [128,128] "r5_left" := by
  simp [newMlaKeyScoreGradDotLoadBRun,State.setReg]

attribute [local irreducible] newMlaKeyScoreGradDotPublish newMlaKeyScoreGradDotLoadARun newMlaKeyScoreGradDotLoadBRun

theorem newMlaKeyScoreGradDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r5_row" "r5_col" "r5_lane" s)
    (reads : ∀ region : RegionName, region ≠ "candidate_vbmm_1" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 131072≤bnd "input3") (right : 131072≤bnd "input2")
    (output : 131072≤bnd "candidate_vbmm_1") :
    let M := profile mla rest
    ∃ t, Trace M bnd newMlaKeyScoreGradDotLoop (s.setReg "r5_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r5_row" "r5_col" "r5_lane" t ∧
      GroupFrame "candidate_vbmm_1" cur (cur+1) s t ∧
      ∀ i, t.mem "candidate_vbmm_1" (dotOffset cur i)=newMlaKeyScoreGradDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r5_group" .nat [] (fun _=>cur)
  have h : NewMlaKeyScoreGradDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := newMlaKeyScoreGradDotLoadARun M active cur h
  have ha : NewMlaKeyScoreGradDotReady a.val cur := newMlaKeyScoreGradDotLoadA_ready M active cur h
  let b := newMlaKeyScoreGradDotLoadBRun M a.val cur ha
  have hb : NewMlaKeyScoreGradDotReady b.val cur := newMlaKeyScoreGradDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := newMlaKeyScoreGradDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (newMlaKeyScoreGradDotLoadB_mem M a.val cur ha).trans aMem
  let xs := newMlaKeyScoreGradDotInputA start cur
  let ys := newMlaKeyScoreGradDotInputB start cur
  have oldX : newMlaKeyScoreGradDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "input3" (by decide) _
  have oldY : newMlaKeyScoreGradDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input2" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r5_left"=some xs := by
    rw [newMlaKeyScoreGradDot_keeps_left M a.val cur ha,newMlaKeyScoreGradDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r5_right"=some ys := by
    rw [newMlaKeyScoreGradDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := newMlaKeyScoreGradDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd newMlaKeyScoreGradDotLoadA active a.val :=
    ⟨a.property,newMlaKeyScoreGradDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd newMlaKeyScoreGradDotLoadB a.val b.val :=
    ⟨b.property,newMlaKeyScoreGradDotLoadB_safe M a.val cur ha bnd right⟩
  have publish : Trace M bnd newMlaKeyScoreGradDotCompute b.val f.val :=
    ⟨f.property,newMlaKeyScoreGradDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,newMlaKeyScoreGradDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    newMlaKeyScoreGradDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [newMlaKeyScoreGradDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (newMlaKeyScoreGradDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem newMlaKeyScoreGradDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 131072≤bounds "input3") (right : 131072≤bounds "input2") (dest : 131072≤bounds "candidate_vbmm_1") :
    ∃ t, Trace (profile mla rest) bounds newMlaKeyScoreGradDot.surfaceBody s t ∧
      GroupFrame "candidate_vbmm_1" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "candidate_vbmm_1" (dotOffset g i)=newMlaKeyScoreGradDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := newMlaKeyScoreGradDotPrepare M s
  have headTrace : Trace M bounds newMlaKeyScoreGradDotHead s head.val :=
    ⟨head.property,newMlaKeyScoreGradDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r5_row" "r5_col" "r5_lane" t ∧
    ∀ region : RegionName, region ≠ "candidate_vbmm_1" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨newMlaKeyScoreGradDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M newMlaKeyScoreGradDotLoop (z.setReg "r5_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds newMlaKeyScoreGradDotLoop (z.setReg "r5_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "candidate_vbmm_1" cur (cur+1) z u ∧
        ∀ i, u.mem "candidate_vbmm_1" (dotOffset cur i)=newMlaKeyScoreGradDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      newMlaKeyScoreGradDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r5_group" newMlaKeyScoreGradDotLoop 8
    "candidate_vbmm_1" (newMlaKeyScoreGradDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [newMlaKeyScoreGradDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean newMlaKeyScoreGradDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
