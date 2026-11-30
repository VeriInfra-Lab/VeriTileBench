import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewGradientScoreGradDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def newGradientScoreGradDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (newGradientScoreGradDotStoredWord (profile mla rest)
    (oracle rest 128 128 128 (newGradientScoreGradDotInputA s cur) (newGradientScoreGradDotInputB s cur)) i)

theorem newGradientScoreGradDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewGradientScoreGradDotReady s cur) :
    (newGradientScoreGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r5_left"=s.regs .bf16 [128,128] "r5_left" := by
  simp [newGradientScoreGradDotLoadBRun,State.setReg]

attribute [local irreducible] newGradientScoreGradDotPublish newGradientScoreGradDotLoadARun newGradientScoreGradDotLoadBRun

theorem newGradientScoreGradDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r5_row" "r5_col" "r5_lane" s)
    (reads : ∀ region : RegionName, region ≠ "candidate_vbmm_1" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<32) (left : 524288≤bnd "input3") (right : 262144≤bnd "input2")
    (output : 524288≤bnd "candidate_vbmm_1") :
    let M := profile mla rest
    ∃ t, Trace M bnd newGradientScoreGradDotLoop (s.setReg "r5_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r5_row" "r5_col" "r5_lane" t ∧
      GroupFrame "candidate_vbmm_1" cur (cur+1) s t ∧
      ∀ i, t.mem "candidate_vbmm_1" (dotOffset cur i)=newGradientScoreGradDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r5_group" .nat [] (fun _=>cur)
  have h : NewGradientScoreGradDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := newGradientScoreGradDotLoadARun M active cur h
  have ha : NewGradientScoreGradDotReady a.val cur := newGradientScoreGradDotLoadA_ready M active cur h
  let b := newGradientScoreGradDotLoadBRun M a.val cur ha
  have hb : NewGradientScoreGradDotReady b.val cur := newGradientScoreGradDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := newGradientScoreGradDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (newGradientScoreGradDotLoadB_mem M a.val cur ha).trans aMem
  let xs := newGradientScoreGradDotInputA start cur
  let ys := newGradientScoreGradDotInputB start cur
  have oldX : newGradientScoreGradDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "input3" (by decide) _
  have oldY : newGradientScoreGradDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input2" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r5_left"=some xs := by
    rw [newGradientScoreGradDot_keeps_left M a.val cur ha,newGradientScoreGradDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r5_right"=some ys := by
    rw [newGradientScoreGradDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := newGradientScoreGradDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd newGradientScoreGradDotLoadA active a.val :=
    ⟨a.property,newGradientScoreGradDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd newGradientScoreGradDotLoadB a.val b.val :=
    ⟨b.property,newGradientScoreGradDotLoadB_safe M a.val cur ha bnd right inside⟩
  have publish : Trace M bnd newGradientScoreGradDotCompute b.val f.val :=
    ⟨f.property,newGradientScoreGradDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,newGradientScoreGradDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    newGradientScoreGradDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [newGradientScoreGradDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (newGradientScoreGradDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem newGradientScoreGradDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 524288≤bounds "input3") (right : 262144≤bounds "input2") (dest : 524288≤bounds "candidate_vbmm_1") :
    ∃ t, Trace (profile mla rest) bounds newGradientScoreGradDot.surfaceBody s t ∧
      GroupFrame "candidate_vbmm_1" 0 32 s t ∧
      ∀ g, g < 32 → ∀ i, t.mem "candidate_vbmm_1" (dotOffset g i)=newGradientScoreGradDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := newGradientScoreGradDotPrepare M s
  have headTrace : Trace M bounds newGradientScoreGradDotHead s head.val :=
    ⟨head.property,newGradientScoreGradDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r5_row" "r5_col" "r5_lane" t ∧
    ∀ region : RegionName, region ≠ "candidate_vbmm_1" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨newGradientScoreGradDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<32) (inv : invariant z) :
      ∃ u, run M newGradientScoreGradDotLoop (z.setReg "r5_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds newGradientScoreGradDotLoop (z.setReg "r5_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "candidate_vbmm_1" cur (cur+1) z u ∧
        ∀ i, u.mem "candidate_vbmm_1" (dotOffset cur i)=newGradientScoreGradDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      newGradientScoreGradDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r5_group" newGradientScoreGradDotLoop 32
    "candidate_vbmm_1" (newGradientScoreGradDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [newGradientScoreGradDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean newGradientScoreGradDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
