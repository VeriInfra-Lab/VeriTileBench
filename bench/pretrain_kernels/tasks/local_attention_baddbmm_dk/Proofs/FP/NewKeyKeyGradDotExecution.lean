import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewKeyKeyGradDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def newKeyKeyGradDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (newKeyKeyGradDotStoredWord (profile mla rest)
    (oracle rest 128 128 128 (newKeyKeyGradDotInputA s cur) (newKeyKeyGradDotInputB s cur)) i)

theorem newKeyKeyGradDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewKeyKeyGradDotReady s cur) :
    (newKeyKeyGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r10_left"=s.regs .bf16 [128,128] "r10_left" := by
  simp [newKeyKeyGradDotLoadBRun,State.setReg]

attribute [local irreducible] newKeyKeyGradDotPublish newKeyKeyGradDotLoadARun newKeyKeyGradDotLoadBRun

theorem newKeyKeyGradDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r10_row" "r10_col" "r10_lane" s)
    (reads : ∀ region : RegionName, region ≠ "candidate_vbmm_2" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<32) (left : 524288≤bnd "input0") (right : 524288≤bnd "candidate_vto_copy_3")
    (output : 524288≤bnd "candidate_vbmm_2") :
    let M := profile mla rest
    ∃ t, Trace M bnd newKeyKeyGradDotLoop (s.setReg "r10_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r10_row" "r10_col" "r10_lane" t ∧
      GroupFrame "candidate_vbmm_2" cur (cur+1) s t ∧
      ∀ i, t.mem "candidate_vbmm_2" (dotOffset cur i)=newKeyKeyGradDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r10_group" .nat [] (fun _=>cur)
  have h : NewKeyKeyGradDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := newKeyKeyGradDotLoadARun M active cur h
  have ha : NewKeyKeyGradDotReady a.val cur := newKeyKeyGradDotLoadA_ready M active cur h
  let b := newKeyKeyGradDotLoadBRun M a.val cur ha
  have hb : NewKeyKeyGradDotReady b.val cur := newKeyKeyGradDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := newKeyKeyGradDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (newKeyKeyGradDotLoadB_mem M a.val cur ha).trans aMem
  let xs := newKeyKeyGradDotInputA start cur
  let ys := newKeyKeyGradDotInputB start cur
  have oldX : newKeyKeyGradDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "input0" (by decide) _
  have oldY : newKeyKeyGradDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "candidate_vto_copy_3" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r10_left"=some xs := by
    rw [newKeyKeyGradDot_keeps_left M a.val cur ha,newKeyKeyGradDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r10_right"=some ys := by
    rw [newKeyKeyGradDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := newKeyKeyGradDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd newKeyKeyGradDotLoadA active a.val :=
    ⟨a.property,newKeyKeyGradDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd newKeyKeyGradDotLoadB a.val b.val :=
    ⟨b.property,newKeyKeyGradDotLoadB_safe M a.val cur ha bnd right⟩
  have publish : Trace M bnd newKeyKeyGradDotCompute b.val f.val :=
    ⟨f.property,newKeyKeyGradDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,newKeyKeyGradDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    newKeyKeyGradDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [newKeyKeyGradDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (newKeyKeyGradDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem newKeyKeyGradDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 524288≤bounds "input0") (right : 524288≤bounds "candidate_vto_copy_3") (dest : 524288≤bounds "candidate_vbmm_2") :
    ∃ t, Trace (profile mla rest) bounds newKeyKeyGradDot.surfaceBody s t ∧
      GroupFrame "candidate_vbmm_2" 0 32 s t ∧
      ∀ g, g < 32 → ∀ i, t.mem "candidate_vbmm_2" (dotOffset g i)=newKeyKeyGradDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := newKeyKeyGradDotPrepare M s
  have headTrace : Trace M bounds newKeyKeyGradDotHead s head.val :=
    ⟨head.property,newKeyKeyGradDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r10_row" "r10_col" "r10_lane" t ∧
    ∀ region : RegionName, region ≠ "candidate_vbmm_2" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨newKeyKeyGradDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<32) (inv : invariant z) :
      ∃ u, run M newKeyKeyGradDotLoop (z.setReg "r10_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds newKeyKeyGradDotLoop (z.setReg "r10_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "candidate_vbmm_2" cur (cur+1) z u ∧
        ∀ i, u.mem "candidate_vbmm_2" (dotOffset cur i)=newKeyKeyGradDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      newKeyKeyGradDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r10_group" newKeyKeyGradDotLoop 32
    "candidate_vbmm_2" (newKeyKeyGradDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [newKeyKeyGradDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean newKeyKeyGradDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
