import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.NewForwardScoreDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def newForwardScoreDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (newForwardScoreDotStoredWord (profile mla rest)
    (oracle rest 128 128 128 (newForwardScoreDotInputA s cur) (newForwardScoreDotInputB s cur)) i)

theorem newForwardScoreDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardScoreDotReady s cur) :
    (newForwardScoreDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r0_left"=s.regs .bf16 [128,128] "r0_left" := by
  simp [newForwardScoreDotLoadBRun,State.setReg]

attribute [local irreducible] newForwardScoreDotPublish newForwardScoreDotLoadARun newForwardScoreDotLoadBRun

theorem newForwardScoreDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r0_row" "r0_col" "r0_lane" s)
    (reads : ∀ region : RegionName, region ≠ "candidate_vbaddbmm" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<32) (left : 524288≤bnd "input0") (right : 262144≤bnd "input1")
    (output : 524288≤bnd "candidate_vbaddbmm") :
    let M := profile mla rest
    ∃ t, Trace M bnd newForwardScoreDotLoop (s.setReg "r0_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r0_row" "r0_col" "r0_lane" t ∧
      GroupFrame "candidate_vbaddbmm" cur (cur+1) s t ∧
      ∀ i, t.mem "candidate_vbaddbmm" (dotOffset cur i)=newForwardScoreDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r0_group" .nat [] (fun _=>cur)
  have h : NewForwardScoreDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := newForwardScoreDotLoadARun M active cur h
  have ha : NewForwardScoreDotReady a.val cur := newForwardScoreDotLoadA_ready M active cur h
  let b := newForwardScoreDotLoadBRun M a.val cur ha
  have hb : NewForwardScoreDotReady b.val cur := newForwardScoreDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := newForwardScoreDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (newForwardScoreDotLoadB_mem M a.val cur ha).trans aMem
  let xs := newForwardScoreDotInputA start cur
  let ys := newForwardScoreDotInputB start cur
  have oldX : newForwardScoreDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "input0" (by decide) _
  have oldY : newForwardScoreDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input1" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r0_left"=some xs := by
    rw [newForwardScoreDot_keeps_left M a.val cur ha,newForwardScoreDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r0_right"=some ys := by
    rw [newForwardScoreDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := newForwardScoreDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd newForwardScoreDotLoadA active a.val :=
    ⟨a.property,newForwardScoreDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd newForwardScoreDotLoadB a.val b.val :=
    ⟨b.property,newForwardScoreDotLoadB_safe M a.val cur ha bnd right inside⟩
  have publish : Trace M bnd newForwardScoreDotCompute b.val f.val :=
    ⟨f.property,newForwardScoreDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,newForwardScoreDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    newForwardScoreDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [newForwardScoreDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (newForwardScoreDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem newForwardScoreDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 524288≤bounds "input0") (right : 262144≤bounds "input1") (dest : 524288≤bounds "candidate_vbaddbmm") :
    ∃ t, Trace (profile mla rest) bounds newForwardScoreDot.surfaceBody s t ∧
      GroupFrame "candidate_vbaddbmm" 0 32 s t ∧
      ∀ g, g < 32 → ∀ i, t.mem "candidate_vbaddbmm" (dotOffset g i)=newForwardScoreDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := newForwardScoreDotPrepare M s
  have headTrace : Trace M bounds newForwardScoreDotHead s head.val :=
    ⟨head.property,newForwardScoreDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r0_row" "r0_col" "r0_lane" t ∧
    ∀ region : RegionName, region ≠ "candidate_vbaddbmm" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨newForwardScoreDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<32) (inv : invariant z) :
      ∃ u, run M newForwardScoreDotLoop (z.setReg "r0_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds newForwardScoreDotLoop (z.setReg "r0_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "candidate_vbaddbmm" cur (cur+1) z u ∧
        ∀ i, u.mem "candidate_vbaddbmm" (dotOffset cur i)=newForwardScoreDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      newForwardScoreDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r0_group" newForwardScoreDotLoop 32
    "candidate_vbaddbmm" (newForwardScoreDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [newForwardScoreDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean newForwardScoreDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
