import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Candidate2Compute
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def candidate2Matrix (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .real (candidate2StoredWord (selected rest)
    (dot rest .fp32 (candidate2InputA (selected rest) s cur) (candidate2InputB (selected rest) s cur)) i)

theorem candidate2_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : Candidate2Ready s cur) :
    (candidate2LoadBRun M s cur h).val.regs .real [128,192] "r2_left"=s.regs .real [128,192] "r2_left" := by
  simp [candidate2LoadBRun,State.setReg]

attribute [local irreducible] candidate2Publish candidate2LoadARun candidate2LoadBRun

theorem candidate2_iterates (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 192 "r2_row" "r2_col" "r2_lane" s)
    (reads : ∀ region : RegionName, region ≠ "candidate_vbmm" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 196608≤bnd "candidate_vto_copy") (right : 196608≤bnd "candidate_vto_copy_1")
    (output : 131072≤bnd "candidate_vbmm") :
    let M := selected rest
    ∃ t, Trace M bnd candidate2Loop (s.setReg "r2_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 192 "r2_row" "r2_col" "r2_lane" t ∧
      GroupFrame "candidate_vbmm" cur (cur+1) s t ∧
      ∀ i, t.mem "candidate_vbmm" (dotOffset cur i)=candidate2Matrix rest start cur i := by
  let M := selected rest
  let active := s.setReg "r2_group" .nat [] (fun _=>cur)
  have h : Candidate2Ready active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := candidate2LoadARun M active cur h
  have ha : Candidate2Ready a.val cur := candidate2LoadA_ready M active cur h
  let b := candidate2LoadBRun M a.val cur ha
  have hb : Candidate2Ready b.val cur := candidate2LoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := candidate2LoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (candidate2LoadB_mem M a.val cur ha).trans aMem
  let xs := candidate2InputA M start cur
  let ys := candidate2InputB M start cur
  have oldX : candidate2InputA M active cur=xs := by
    funext i
    apply congrArg M.fp32Load
    apply congrArg (Cell.read .real)
    exact reads "candidate_vto_copy" (by decide) _
  have oldY : candidate2InputB M a.val cur=ys := by
    funext i
    apply congrArg M.fp32Load
    apply congrArg (Cell.read .real)
    rw [aMem]
    exact reads "candidate_vto_copy_1" (by decide) _
  have lx : b.val.regs .real [128,192] "r2_left"=some xs := by
    rw [candidate2_keeps_left M a.val cur ha,candidate2LoadA_reg M active cur h,oldX]
  have ly : b.val.regs .real [192,128] "r2_right"=some ys := by
    rw [candidate2LoadB_reg M a.val cur ha,oldY]
  let z := dot rest .fp32 xs ys
  have compute (prec : Option ComputeDType) :
      M.dot prec (batch:=[]) xs ys=some z :=
    dot_real rest prec xs ys
  let f := candidate2Publish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd candidate2LoadA active a.val :=
    ⟨a.property,candidate2LoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd candidate2LoadB a.val b.val :=
    ⟨b.property,candidate2LoadB_safe M a.val cur ha bnd right inside⟩
  have publish : Trace M bnd candidate2Compute b.val f.val :=
    ⟨f.property,candidate2_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,candidate2_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    candidate2_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [candidate2_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (candidate2_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem candidate2_execution (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 196608≤bounds "candidate_vto_copy") (right : 196608≤bounds "candidate_vto_copy_1") (dest : 131072≤bounds "candidate_vbmm") :
    ∃ t, Trace (selected rest) bounds candidate2.surfaceBody s t ∧
      GroupFrame "candidate_vbmm" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "candidate_vbmm" (dotOffset g i)=candidate2Matrix rest s g i := by
  let M := selected rest
  let head := candidate2Prepare M s
  have headTrace : Trace M bounds candidate2Head s head.val :=
    ⟨head.property,candidate2_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 192 "r2_row" "r2_col" "r2_lane" t ∧
    ∀ region : RegionName, region ≠ "candidate_vbmm" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨candidate2_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M candidate2Loop (z.setReg "r2_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds candidate2Loop (z.setReg "r2_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "candidate_vbmm" cur (cur+1) z u ∧
        ∀ i, u.mem "candidate_vbmm" (dotOffset cur i)=candidate2Matrix rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      candidate2_iterates rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r2_group" candidate2Loop 8
    "candidate_vbmm" (candidate2Matrix rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [candidate2_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean candidate2_execution
end
end VeriTile.Triton.FP.TEMlaPair.Forward
