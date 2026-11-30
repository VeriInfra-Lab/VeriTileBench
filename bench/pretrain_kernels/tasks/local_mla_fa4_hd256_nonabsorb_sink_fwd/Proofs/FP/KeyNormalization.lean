import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.KeyProjection
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.KeyNormalization

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp one16 sixteen32 witnessRest)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Outside)
open QueryNormalization

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 21000000

structure Layout where
  scratchPrefix : String
  firstRegister : Nat

def originalLayout : Layout := ⟨"",32⟩
def candidateLayout : Layout := ⟨"candidate_",30⟩

def Layout.region (layout : Layout) (name : String) : RegionName :=
  ⟨layout.scratchPrefix ++ name⟩

private def register (layout : Layout) (i : Nat) : String :=
  "r" ++ toString (layout.firstRegister+i)

private def squareLayout (layout : Layout) : Square.Layout :=
  ⟨register layout 0, layout.region "vto_copy_20", layout.region "vpow_2"⟩

private def meanLayout (layout : Layout) : Mean.Layout :=
  ⟨register layout 1, layout.region "vpow_2", layout.region "vmean_1"⟩

private def epsilonLayout (layout : Layout) : AddEpsilon.Layout :=
  ⟨register layout 2, layout.region "vmean_1", layout.region "vadd_3"⟩

private def inverseLayout (layout : Layout) : ReciprocalRoot.Layout :=
  ⟨register layout 3, layout.region "vadd_3", layout.region "vrsqrt_1"⟩

private def normalizeLayout (layout : Layout) : Normalize.Layout :=
  ⟨register layout 4, layout.region "vto_copy_20", layout.region "vrsqrt_1", layout.region "vmul_10"⟩

private def scaleLayout (layout : Layout) : Scale.Layout :=
  ⟨register layout 5, layout.region "vto_copy_4", layout.region "vmul_10", layout.region "vmul_11"⟩

private def castLayout (layout : Layout) : Narrow.Layout :=
  ⟨register layout 6, layout.region "vmul_11", layout.region "vto_copy_21"⟩

def writes (layout : Layout) : List (RegionName × Nat) :=
  [(layout.region "vpow_2",65536),
   (layout.region "vmean_1",256),
   (layout.region "vadd_3",256),
   (layout.region "vrsqrt_1",256),
   (layout.region "vmul_10",65536),
   (layout.region "vmul_11",65536),
   (layout.region "vto_copy_21",65536)]

def capacity (layout : Layout) : List (RegionName × Nat) :=
  (layout.region "vto_copy_20",65536) :: (layout.region "vto_copy_4",256) :: writes layout

def code (layout : Layout) : List ComputeStmt :=
  (Square.code (squareLayout layout) 65536).surfaceBody ++
  (Mean.code (meanLayout layout) 256).surfaceBody ++
  (AddEpsilon.code (epsilonLayout layout) 256).surfaceBody ++
  (ReciprocalRoot.code (inverseLayout layout) 256).surfaceBody ++
  (Normalize.code (normalizeLayout layout) 65536).surfaceBody ++
  (Scale.code (scaleLayout layout) 65536).surfaceBody ++
  (Narrow.code (castLayout layout) 65536).surfaceBody

private theorem one_write {s t : State Word} {r : RegionName} {n : Nat}
    (frame : ∀ q i, q ≠ r ∨ n ≤ i → t.mem q i = s.mem q i) :
    Frames [(r,n)] s t :=
  fun q i outside => frame q i (outside (r,n) (by simp))

theorem retain_words {s t : State Word} {windows : List (RegionName × Nat)}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word} (frame : Frames windows s t)
    (unwritten : r ∉ windows.map Prod.fst) (before : MemoryAs s r n word) :
    MemoryAs t r n word := by
  intro i hi
  apply Eq.trans (frame r i ?_) (before i hi)
  intro port present
  left
  intro same
  exact unwritten (List.mem_map.mpr ⟨port,present,same.symm⟩)

attribute [local irreducible] Square.run Mean.run AddEpsilon.run ReciprocalRoot.run
  Normalize.run Scale.run Narrow.run in
theorem execute (layout : Layout) (primitive : Algebra Word) (bounds : RegionName → Nat)
    (fits : (capacity layout).all (fun port => decide (port.2 ≤ bounds port.1)) = Bool.true)
    (s : State Word)
    (wide : MemoryAs s (layout.region "vto_copy_20") 65536 (fun _ => fp sixteen32))
    (coefficient : MemoryAs s (layout.region "vto_copy_4") 256 (fun _ => bf one16)) :
    ∃ t, Trace (VeriTile.Triton.FP.NonAbsorbWideScore.model primitive) bounds (code layout) s t ∧
      MemoryAs t (layout.region "vto_copy_21") 65536 (fun _ => bf one16) ∧
      Frames (writes layout) s t := by
  let M := VeriTile.Triton.FP.NonAbsorbWideScore.model primitive
  have fit (r : RegionName) (n : Nat) (present : (r,n) ∈ capacity layout) : n ≤ bounds r :=
    of_decide_eq_true (List.all_eq_true.mp fits (r,n) present)
  let step0 := Square.run (squareLayout layout) primitive 65536 s
  have ran0 : Trace M bounds (Square.code (squareLayout layout) 65536).surfaceBody s step0.val :=
    ⟨step0.property, Square.safe (squareLayout layout) primitive 65536 s bounds
      (fit _ _ (by simp [squareLayout,capacity,writes])) (Nat.le_refl _) (fit _ _ (by simp [squareLayout,capacity,writes]))⟩
  have f0 : Frames [((squareLayout layout).result,65536)] s step0.val :=
    one_write (Square.frame (squareLayout layout) primitive 65536 s)
  have word0 := Square.words (squareLayout layout) primitive 65536 s (Nat.le_refl _) wide
  let step1 := Mean.run (meanLayout layout) primitive 256 step0.val
  have ran1 : Trace M bounds (Mean.code (meanLayout layout) 256).surfaceBody step0.val step1.val :=
    ⟨step1.property, Mean.safe (meanLayout layout) primitive 256 step0.val bounds
      (fit _ _ (by simp [meanLayout,capacity,writes])) (Nat.le_refl _) (fit _ _ (by simp [meanLayout,capacity,writes]))⟩
  have f1 : Frames [((meanLayout layout).result,256)] step0.val step1.val :=
    one_write (Mean.frame (meanLayout layout) primitive 256 step0.val)
  have word1 := Mean.words (meanLayout layout) primitive 256 step0.val (Nat.le_refl _) word0
  let step2 := AddEpsilon.run (epsilonLayout layout) primitive 256 step1.val
  have ran2 : Trace M bounds (AddEpsilon.code (epsilonLayout layout) 256).surfaceBody step1.val step2.val :=
    ⟨step2.property, AddEpsilon.safe (epsilonLayout layout) primitive 256 step1.val bounds
      (fit _ _ (by simp [epsilonLayout,capacity,writes])) (Nat.le_refl _) (fit _ _ (by simp [epsilonLayout,capacity,writes]))⟩
  have f2 : Frames [((epsilonLayout layout).result,256)] step1.val step2.val :=
    one_write (AddEpsilon.frame (epsilonLayout layout) primitive 256 step1.val)
  have word2 := AddEpsilon.words (epsilonLayout layout) primitive 256 step1.val (Nat.le_refl _) word1
  let step3 := ReciprocalRoot.run (inverseLayout layout) primitive 256 step2.val
  have ran3 : Trace M bounds (ReciprocalRoot.code (inverseLayout layout) 256).surfaceBody step2.val step3.val :=
    ⟨step3.property, ReciprocalRoot.safe (inverseLayout layout) primitive 256 step2.val bounds
      (fit _ _ (by simp [inverseLayout,capacity,writes])) (Nat.le_refl _) (fit _ _ (by simp [inverseLayout,capacity,writes]))⟩
  have f3 : Frames [((inverseLayout layout).result,256)] step2.val step3.val :=
    one_write (ReciprocalRoot.frame (inverseLayout layout) primitive 256 step2.val)
  have word3 := ReciprocalRoot.words (inverseLayout layout) primitive 256 step2.val (Nat.le_refl _) word2
  have keptWide := retain_words (((f0.append f1).append f2).append f3)
    (by simp [squareLayout,meanLayout,epsilonLayout,inverseLayout,Layout.region,String.append_right_inj]) wide
  let step4 := Normalize.run (normalizeLayout layout) primitive 65536 step3.val
  have ran4 : Trace M bounds (Normalize.code (normalizeLayout layout) 65536).surfaceBody step3.val step4.val :=
    ⟨step4.property, Normalize.safe (normalizeLayout layout) primitive 65536 step3.val bounds
      (fit _ _ (by simp [normalizeLayout,capacity,writes])) (fit _ _ (by simp [normalizeLayout,capacity,writes])) (Nat.le_refl _) (fit _ _ (by simp [normalizeLayout,capacity,writes]))⟩
  have f4 : Frames [((normalizeLayout layout).result,65536)] step3.val step4.val :=
    one_write (Normalize.frame (normalizeLayout layout) primitive 65536 step3.val)
  have word4 := Normalize.words (normalizeLayout layout) primitive 65536 step3.val (Nat.le_refl _) keptWide word3
  have keptCoefficient := retain_words ((((f0.append f1).append f2).append f3).append f4)
    (by simp [squareLayout,meanLayout,epsilonLayout,inverseLayout,normalizeLayout,Layout.region,String.append_right_inj]) coefficient
  let step5 := Scale.run (scaleLayout layout) primitive 65536 step4.val
  have ran5 : Trace M bounds (Scale.code (scaleLayout layout) 65536).surfaceBody step4.val step5.val :=
    ⟨step5.property, Scale.safe (scaleLayout layout) primitive 65536 step4.val bounds
      (fit _ _ (by simp [scaleLayout,capacity,writes])) (fit _ _ (by simp [scaleLayout,capacity,writes])) (Nat.le_refl _) (fit _ _ (by simp [scaleLayout,capacity,writes]))⟩
  have f5 : Frames [((scaleLayout layout).result,65536)] step4.val step5.val :=
    one_write (Scale.frame (scaleLayout layout) primitive 65536 step4.val)
  have word5 := Scale.words (scaleLayout layout) primitive 65536 step4.val (Nat.le_refl _) keptCoefficient word4
  let step6 := Narrow.run (castLayout layout) primitive 65536 step5.val
  have ran6 : Trace M bounds (Narrow.code (castLayout layout) 65536).surfaceBody step5.val step6.val :=
    ⟨step6.property, Narrow.safe (castLayout layout) primitive 65536 step5.val bounds
      (fit _ _ (by simp [castLayout,capacity,writes])) (Nat.le_refl _) (fit _ _ (by simp [castLayout,capacity,writes]))⟩
  have f6 : Frames [((castLayout layout).result,65536)] step5.val step6.val :=
    one_write (Narrow.frame (castLayout layout) primitive 65536 step5.val)
  have word6 := Narrow.words (castLayout layout) primitive 65536 step5.val (Nat.le_refl _) word5
  refine ⟨step6.val, ?_, word6, ?_⟩
  · exact ((((((ran0.concat ran1).concat ran2).concat ran3).concat ran4).concat ran5).concat ran6)
  · exact ((((((f0.append f1).append f2).append f3).append f4).append f5).append f6)

#axiomsClean execute

theorem original_source :
    (Kernels.original.surfaceBody.drop 169).take 36 = code originalLayout := rfl

theorem candidate_source :
    (Kernels.candidate.surfaceBody.drop 160).take 36 = code candidateLayout := rfl

#axiomsClean original_source
#axiomsClean candidate_source

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.KeyNormalization
