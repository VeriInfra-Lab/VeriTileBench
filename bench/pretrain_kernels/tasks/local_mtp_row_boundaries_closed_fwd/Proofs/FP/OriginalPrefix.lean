import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.ValuesSort
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.IndicesSort

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton
open VeriTile.Triton.FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Window Frames Outside)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7200000

def originalPrefixCode :=
  originalFlags.surfaceBody ++ originalMarkers.surfaceBody ++ originalSortValues.surfaceBody ++
    originalSortIndices.surfaceBody

def originalPrefixWrites : List Window :=
  [("veq",127),("vwhere",127),("vsort_value",127),("vsort_index",127)]

structure OriginalBounds (b : RegionName→Nat) : Prop where
  input : 127≤b "input0"
  flags : 127≤b "veq"
  markers : 127≤b "vwhere"
  values : 127≤b "vsort_value"
  indices : 127≤b "vsort_index"

theorem marker_readback (flags : Lane→Bool) (a c : Lane) (ab : a.val<c.val)
    (which : ∀ i : Lane, flags i=Bool.true ↔ i=a ∨ i=c) (j : Fin 2) :
    Int.ofNat (marker flags ⟨index flags ⟨j.val,j.isLt.trans (by decide)⟩,index_bound _ _⟩)=
      BoundaryPair a c j := by
  obtain ⟨first,second⟩ := first_two_ranks flags a c ab which
  let z : Lane := ⟨j.val,j.isLt.trans (by decide)⟩
  change Int.ofNat (marker flags ⟨index flags z,index_bound _ _⟩)=_
  by_cases zero : j.val=0
  · have idx : index flags z=a.val := index_one flags z a (first.trans zero.symm)
    have chosen : (⟨index flags z,index_bound _ _⟩ : Lane)=a := Fin.ext idx
    rw [chosen]
    simp [BoundaryPair,zero,marker,(which a).mpr (Or.inl rfl)]
  · have one : j.val=1 := by omega
    have idx : index flags z=c.val := index_one flags z c (second.trans one.symm)
    have chosen : (⟨index flags z,index_bound _ _⟩ : Lane)=c := Fin.ext idx
    rw [chosen]
    simp [BoundaryPair,zero,marker,(which c).mpr (Or.inr rfl)]

attribute [local irreducible] originalFlagsRun originalMarkersRun

theorem original_prefix {α : Type} [Inhabited α] (M : Algebra α) (b : RegionName→Nat) (s : State α)
    (bounds : OriginalBounds b) (a c : Lane) (order : a.val<c.val)
    (which : ∀ i : Lane, inputFlags s i=Bool.true ↔ i=a ∨ i=c) :
    ∃ t, VeriTile.Triton.FP.StableTopKScratch.Trace M b originalPrefixCode s t ∧ Frames originalPrefixWrites s t ∧
      ∀ j : Fin 2, (t.mem "vsort_value" j.val).read .int=BoundaryPair a c j := by
  let flags := inputFlags s
  let flagsStage := originalFlagsRun 127 M s
  let markers := originalMarkersRun 127 M flagsStage.val
  have flagTrace : VeriTile.Triton.FP.StableTopKScratch.Trace M b originalFlags.surfaceBody s flagsStage.val :=
    ⟨flagsStage.property,originalFlags_safe 127 M s b bounds.flags bounds.input⟩
  have markerTrace : VeriTile.Triton.FP.StableTopKScratch.Trace M b originalMarkers.surfaceBody flagsStage.val markers.val :=
    ⟨markers.property,originalMarkers_safe 127 M flagsStage.val b bounds.markers bounds.flags⟩
  have memory : SortInput markers.val flags := by
    intro i
    rw [originalMarkers_cell 127 M flagsStage.val i,Cell.read_same,originalFlags_cell 127 M s i,Cell.read_same]
    change (if flags i then 1+Int.ofNat i.val else 129) = Int.ofNat (marker flags i)
    cases h : flags i <;> simp [h,marker] <;> omega
  obtain ⟨v,vtrace,vframe,vwords⟩ := sortValues 127 (by decide) M markers.val flags memory b bounds.markers bounds.values
  have indexMemory : SortInput v flags := by
    intro i
    rw [outside_write vframe (by decide : ("vwhere" : RegionName) ≠ "vsort_value")]
    exact memory i
  obtain ⟨t,itrace,iframe,_⟩ := sortIndices 127 (by decide) M v flags indexMemory b bounds.markers bounds.indices
  have flagFrame : Frames [("veq",127)] s flagsStage.val := one_write _ _ (originalFlags_frame 127 M s)
  have markerFrame : Frames [("vwhere",127)] flagsStage.val markers.val := one_write _ _ (originalMarkers_frame 127 M flagsStage.val)
  refine ⟨t,flagTrace.concat (markerTrace.concat (vtrace.concat itrace)),
    flagFrame.append (markerFrame.append (vframe.append iframe)),?_⟩
  intro j
  rw [outside_write iframe (by decide : ("vsort_value" : RegionName) ≠ "vsort_index")]
  have cell := vwords ⟨j.val,j.isLt.trans (by decide)⟩
  simp only [Fin.val_mk] at cell
  rw [cell,Cell.read_same]
  exact marker_readback flags a c order which j

#axiomsClean original_prefix
end
end VeriTile.Triton.FP.MTPBoundary
