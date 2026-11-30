import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.Frames
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.ScanExecution

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton
open VeriTile.Triton.FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Window Frames)
noncomputable section
set_option maxRecDepth 13000
set_option maxHeartbeats 6000000

def candidateHeadCode :=
  candidateFlags.surfaceBody ++ candidateBits.surfaceBody ++ candidateCumsum.surfaceBody

def candidateHeadWrites : List Window :=
  [("candidate_veq",127),("candidate_vto_copy",127),("candidate_vcumsum",127)]

def ScanWords {α : Type} [Inhabited α] (s : State α) (flags : Lane→Bool) : Prop :=
  (∀ i : Lane, (s.mem "candidate_veq" i.val).read .bool=flags i) ∧
    (∀ i : Lane, (s.mem "candidate_vcumsum" i.val).read .int=Int.ofNat (scanPrefix flags i 127))

attribute [local irreducible] candidateFlagsRun candidateBitsRun

theorem candidate_head {α : Type} [Inhabited α] (M : Algebra α) (b : RegionName→Nat) (s : State α)
    (input : 127≤b "input0") (flagsBound : 127≤b "candidate_veq")
    (bitsBound : 127≤b "candidate_vto_copy") (scanBound : 127≤b "candidate_vcumsum") :
    ∃ t, VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateHeadCode s t ∧ Frames candidateHeadWrites s t ∧ ScanWords t (inputFlags s) := by
  let flags := inputFlags s
  let first := candidateFlagsRun 127 M s
  let second := candidateBitsRun 127 M first.val
  have flagsTrace : VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateFlags.surfaceBody s first.val :=
    ⟨first.property,candidateFlags_safe 127 M s b flagsBound input⟩
  have bitsTrace : VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateBits.surfaceBody first.val second.val :=
    ⟨second.property,candidateBits_safe 127 M first.val b bitsBound flagsBound⟩
  have bits (i : Lane) : (second.val.mem "candidate_vto_copy" i.val).read .int =
      (if flags i then 1 else 0) := by
    rw [candidateBits_cell 127 M first.val i,candidateFlags_cell 127 M s i]
    rfl
  obtain ⟨u,scanTrace,scanFrame,words⟩ := cumsum_executes 127 (by decide) M second.val flags b bits bitsBound scanBound
  have firstFrame : Frames [("candidate_veq",127)] s first.val :=
    one_write _ _ (candidateFlags_frame 127 M s)
  have secondFrame : Frames [("candidate_vto_copy",127)] first.val second.val :=
    one_write _ _ (candidateBits_frame 127 M first.val)
  refine ⟨u,flagsTrace.concat (bitsTrace.concat scanTrace),
    firstFrame.append (secondFrame.append scanFrame),?_,?_⟩
  · intro i
    rw [outside_write scanFrame (by decide : ("candidate_veq" : RegionName) ≠ "candidate_vcumsum"),
      outside_write secondFrame (by decide : ("candidate_veq" : RegionName) ≠ "candidate_vto_copy"),
      candidateFlags_cell 127 M s i]
    rfl
  · intro i
    rw [words i]
    rfl

#axiomsClean candidate_head
end
end VeriTile.Triton.FP.MTPBoundary
