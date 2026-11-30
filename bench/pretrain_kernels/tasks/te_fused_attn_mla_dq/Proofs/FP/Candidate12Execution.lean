import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.Candidate12Compute
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def queryCandidate12Matrix (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,192]) : Cell Carrier :=
  Cell.mk .real (queryCandidate12StoredWord (selected rest)
    (dot rest .fp32 (queryCandidate12InputA (selected rest) s cur) (queryCandidate12InputB (selected rest) s cur)) i)

theorem queryCandidate12_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryCandidate12Ready s cur) :
    (queryCandidate12LoadBRun M s cur h).val.regs .real [128,128] "r12_left"=s.regs .real [128,128] "r12_left" := by
  simp [queryCandidate12LoadBRun,State.setReg]

attribute [local irreducible] queryCandidate12Publish queryCandidate12LoadARun queryCandidate12LoadBRun

theorem queryCandidate12_iterates (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : TiledDot.Axes 128 192 128 "r12_row" "r12_col" "r12_lane" s)
    (reads : ∀ region : RegionName, region ≠ "candidate_vbmm_3" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 131072≤bnd "candidate_vmul_1") (right : 196608≤bnd "candidate_vto_copy_1")
    (output : 196608≤bnd "candidate_vbmm_3") :
    let M := selected rest
    ∃ t, Trace M bnd queryCandidate12Loop (s.setReg "r12_group" .nat [] (fun _=>cur)) t ∧
      TiledDot.Axes 128 192 128 "r12_row" "r12_col" "r12_lane" t ∧
      TiledDot.GroupFrame [128,192] "candidate_vbmm_3" cur (cur+1) s t ∧
      ∀ i, t.mem "candidate_vbmm_3" (TiledDot.offset [128,192] cur i)=queryCandidate12Matrix rest start cur i := by
  let M := selected rest
  let active := s.setReg "r12_group" .nat [] (fun _=>cur)
  have h : QueryCandidate12Ready active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := queryCandidate12LoadARun M active cur h
  have ha : QueryCandidate12Ready a.val cur := queryCandidate12LoadA_ready M active cur h
  let b := queryCandidate12LoadBRun M a.val cur ha
  have hb : QueryCandidate12Ready b.val cur := queryCandidate12LoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := queryCandidate12LoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (queryCandidate12LoadB_mem M a.val cur ha).trans aMem
  let xs := queryCandidate12InputA M start cur
  let ys := queryCandidate12InputB M start cur
  have oldX : queryCandidate12InputA M active cur=xs := by
    funext i
    apply congrArg M.fp32Load
    apply congrArg (Cell.read .real)
    exact reads "candidate_vmul_1" (by decide) _
  have oldY : queryCandidate12InputB M a.val cur=ys := by
    funext i
    apply congrArg M.fp32Load
    apply congrArg (Cell.read .real)
    rw [aMem]
    exact reads "candidate_vto_copy_1" (by decide) _
  have lx : b.val.regs .real [128,128] "r12_left"=some xs := by
    rw [queryCandidate12_keeps_left M a.val cur ha,queryCandidate12LoadA_reg M active cur h,oldX]
  have ly : b.val.regs .real [128,192] "r12_right"=some ys := by
    rw [queryCandidate12LoadB_reg M a.val cur ha,oldY]
  let z := dot rest .fp32 xs ys
  have compute (prec : Option ComputeDType) :
      M.dot prec (batch:=[]) xs ys=some z :=
    dot_real rest prec xs ys
  let f := queryCandidate12Publish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd queryCandidate12LoadA active a.val :=
    ⟨a.property,queryCandidate12LoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd queryCandidate12LoadB a.val b.val :=
    ⟨b.property,queryCandidate12LoadB_safe M a.val cur ha bnd right⟩
  have publish : Trace M bnd queryCandidate12Compute b.val f.val :=
    ⟨f.property,queryCandidate12_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,queryCandidate12_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    queryCandidate12_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [queryCandidate12_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (queryCandidate12_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem queryCandidate12_execution (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 131072≤bounds "candidate_vmul_1") (right : 196608≤bounds "candidate_vto_copy_1") (dest : 196608≤bounds "candidate_vbmm_3") :
    ∃ t, Trace (selected rest) bounds queryCandidate12.surfaceBody s t ∧
      TiledDot.GroupFrame [128,192] "candidate_vbmm_3" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "candidate_vbmm_3" (TiledDot.offset [128,192] g i)=queryCandidate12Matrix rest s g i := by
  let M := selected rest
  let head := queryCandidate12Prepare M s
  have headTrace : Trace M bounds queryCandidate12Head s head.val :=
    ⟨head.property,queryCandidate12_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    TiledDot.Axes 128 192 128 "r12_row" "r12_col" "r12_lane" t ∧
    ∀ region : RegionName, region ≠ "candidate_vbmm_3" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨queryCandidate12_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M queryCandidate12Loop (z.setReg "r12_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds queryCandidate12Loop (z.setReg "r12_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ TiledDot.GroupFrame [128,192] "candidate_vbmm_3" cur (cur+1) z u ∧
        ∀ i, u.mem "candidate_vbmm_3" (TiledDot.offset [128,192] cur i)=queryCandidate12Matrix rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      queryCandidate12_iterates rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := TiledDot.group_range [128,192] M bounds "r12_group" queryCandidate12Loop 8
    "candidate_vbmm_3" (queryCandidate12Matrix rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [queryCandidate12_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean queryCandidate12_execution
end
end VeriTile.Triton.FP.TEMlaPair.Forward
