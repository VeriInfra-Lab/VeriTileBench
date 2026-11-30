import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair30
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] ComputeKernel.surfaceBody original30 candidate30 widthOriginal30 widthCandidate30

theorem packStep (M : Algebra Word) (b : RegionName → Nat) (code : List ComputeStmt)
    (q : RegionName) (n : Nat) (s t : State Word) (runs : Trace M b code s t)
    (frame : ∀ r i, r ≠ q ∨ n ≤ i → t.mem r i = s.mem r i) :
    ∃ t, WriteStep M b code q n s t :=
  Exists.intro t (WriteStep.mk runs frame)

attribute [local irreducible] runOriginal30 in
private theorem traceOriginal30 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    Trace (model rest) b original30.surfaceBody s (runOriginal30 rest 196608 s).val := by
  let next := runOriginal30 rest 196608 s
  have executed : Trace (model rest) b (widthOriginal30 196608).surfaceBody s next.val := by
    constructor
    · exact next.property
    · exact safeOriginal30 rest 196608 s b (fit "vcat_5" 73728 (by decide))
        (fit "vcat_6" 73728 (by decide)) (fit "input1" 98304 (by decide))
        (Nat.le_refl _) (fit "vcat_7" 196608 (by decide))
  have same : (widthOriginal30 196608).surfaceBody=original30.surfaceBody :=
    congrArg ComputeKernel.surfaceBody widthOriginal30_exact
  exact same ▸ executed

attribute [local irreducible] runOriginal30 in
theorem executeOriginal30 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original30.surfaceBody "vcat_7" 196608 s t :=
  packStep (model rest) b original30.surfaceBody "vcat_7" 196608
    s (runOriginal30 rest 196608 s).val (traceOriginal30 rest b fit s)
    (frameOriginal30 rest 196608 s)

#axiomsClean executeOriginal30

attribute [local irreducible] runCandidate30 in
private theorem traceCandidate30 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    Trace (model rest) b candidate30.surfaceBody s (runCandidate30 rest 196608 s).val := by
  let next := runCandidate30 rest 196608 s
  have executed : Trace (model rest) b (widthCandidate30 196608).surfaceBody s next.val := by
    constructor
    · exact next.property
    · exact safeCandidate30 rest 196608 s b (fit "candidate_vcat_3" 73728 (by decide))
        (fit "candidate_vcat_5" 73728 (by decide)) (fit "input1" 98304 (by decide))
        (Nat.le_refl _) (fit "candidate_vcat_6" 196608 (by decide))
  have same : (widthCandidate30 196608).surfaceBody=candidate30.surfaceBody :=
    congrArg ComputeKernel.surfaceBody widthCandidate30_exact
  exact same ▸ executed

attribute [local irreducible] runCandidate30 in
theorem executeCandidate30 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate30.surfaceBody "candidate_vcat_6" 196608 s t :=
  packStep (model rest) b candidate30.surfaceBody "candidate_vcat_6" 196608
    s (runCandidate30 rest 196608 s).val (traceCandidate30 rest b fit s)
    (frameCandidate30 rest 196608 s)

#axiomsClean executeCandidate30

attribute [local irreducible] runOriginal30 runCandidate30 in
theorem agree30 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original30.surfaceBody "vcat_7" 196608 s x)
    (right : WriteStep (model rest) b candidate30.surfaceBody "candidate_vcat_6" 196608 t y)
    (a28 : Q24 "vcat_5" "candidate_vcat_3" s t)
    (a29 : Q24 "vcat_6" "candidate_vcat_5" s t)
    (keyResidual : SameInput "input1" 98304 s t)
    : Q64 "vcat_7" "candidate_vcat_6" x y := by
  let x' := runOriginal30 rest 196608 s
  let y' := runCandidate30 rest 196608 t
  have leftRan : run (model rest) original30.surfaceBody s=some x'.val := by
    rw [←widthOriginal30_exact]
    exact x'.property
  have rightRan : run (model rest) candidate30.surfaceBody t=some y'.val := by
    rw [←widthCandidate30_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired30 rest s t a28 a29 keyResidual

#axiomsClean agree30
end
end VeriTile.Triton.FP.MLARotary.Forward
