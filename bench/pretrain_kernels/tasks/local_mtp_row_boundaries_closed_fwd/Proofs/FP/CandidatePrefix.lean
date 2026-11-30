import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.CandidateFirst
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.CandidateSecond
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.DenseOutput
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.OutputBase

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton
open VeriTile.Triton.FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Window Frames Outside)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7200000

def candidatePrefixCode :=
  candidateHeadCode ++ firstCode ++ secondCode ++ candidateStack.surfaceBody

def candidatePrefixWrites : List Window :=
  candidateHeadWrites ++ firstWrites ++ secondWrites ++ ([("candidate_vstack",2)] : List Window)

structure CandidateBounds (b : RegionName→Nat) : Prop where
  input : 127≤b "input0"
  flags : 127≤b "candidate_veq"
  bits : 127≤b "candidate_vto_copy"
  scan : 127≤b "candidate_vcumsum"
  firstChoose : 127≤b "candidate_veq_1"
  firstMask : 127≤b "candidate_vbitwise_and"
  firstPosition : 127≤b "candidate_vwhere"
  firstSum : 1≤b "candidate_vsum_1"
  secondChoose : 127≤b "candidate_veq_2"
  secondMask : 127≤b "candidate_vbitwise_and_1"
  secondPosition : 127≤b "candidate_vwhere_1"
  secondSum : 1≤b "candidate_vsum_2"
  stack : 2≤b "candidate_vstack"

attribute [local irreducible] candidateStackRun

theorem candidate_prefix {α : Type} [Inhabited α] (M : Algebra α) (b : RegionName→Nat) (s : State α)
    (bounds : CandidateBounds b) (a c : Lane) (order : a.val<c.val)
    (flags : ∀ i : Lane, inputFlags s i=Bool.true ↔ i=a ∨ i=c) :
    ∃ t, VeriTile.Triton.FP.StableTopKScratch.Trace M b candidatePrefixCode s t ∧ Frames candidatePrefixWrites s t ∧
      ∀ j : Fin 2, (t.mem "candidate_vstack" j.val).read .int=BoundaryPair a c j := by
  obtain ⟨h,headTrace,headFrame,scan⟩ := candidate_head M b s bounds.input bounds.flags bounds.bits bounds.scan
  obtain ⟨f,firstTrace,firstFrame,firstWord⟩ := first_position M b h (inputFlags s) scan bounds.flags bounds.scan
    bounds.firstChoose bounds.firstMask bounds.firstPosition bounds.firstSum
  have flagMem (reg : RegionName) (i : Nat)
      (needed : reg="candidate_veq" ∨ reg="candidate_vcumsum") : f.mem reg i=h.mem reg i := by
    apply firstFrame
    rcases needed with rfl|rfl
    all_goals exact outside_of_region firstWrites _ i (by decide)
  have scan' : ScanWords f (inputFlags s) := by
    constructor
    · intro i
      rw [flagMem "candidate_veq" i.val (Or.inl rfl)]
      exact scan.1 i
    · intro i
      rw [flagMem "candidate_vcumsum" i.val (Or.inr rfl)]
      exact scan.2 i
  obtain ⟨v,secondTrace,secondFrame,secondWord⟩ := second_position M b f (inputFlags s) scan' bounds.flags bounds.scan
    bounds.secondChoose bounds.secondMask bounds.secondPosition bounds.secondSum
  have firstPreserved : v.mem "candidate_vsum_1" 0=f.mem "candidate_vsum_1" 0 :=
    secondFrame "candidate_vsum_1" 0 (outside_of_region secondWrites _ _ (by decide))
  let pair := candidateStackRun 2 M v
  have stackTrace : VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateStack.surfaceBody v pair.val :=
    ⟨pair.property,candidateStack_safe 2 M v b bounds.stack bounds.firstSum bounds.secondSum⟩
  have stackFrame : Frames [("candidate_vstack",2)] v pair.val := one_write _ _ (candidateStack_frame 2 M v)
  refine ⟨pair.val,headTrace.concat (firstTrace.concat (secondTrace.concat stackTrace)),
    headFrame.append (firstFrame.append (secondFrame.append stackFrame)),?_⟩
  intro j
  rw [candidateStack_cell 2 M v j,Cell.read_same,firstPreserved,firstWord,secondWord]
  rw [position_first (inputFlags s) a c order flags,position_second (inputFlags s) a c order flags]
  unfold BoundaryPair
  have eq : j.val<1 ↔ j.val=0 := by omega
  simp only [eq, Cell.read_same]

#axiomsClean candidate_prefix
end
end VeriTile.Triton.FP.MTPBoundary
