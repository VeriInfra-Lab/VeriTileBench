import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchBase
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixRelation

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Window Outside Frames SharedWrite)
noncomputable section

inductive Slot where
  | input | nan | sigmoid | expertBias | isnan | clean | sortedValue | sortedIndex
  | gathered | total | guardedTotal | normalized | weighted | scattered | out
  deriving DecidableEq

def Slot.region (d : Scratch) : Slot → RegionName
  | .input => "input0"
  | .nan => d.nan
  | .sigmoid => d.sigmoid
  | .expertBias => d.expertBias
  | .isnan => d.isnan
  | .clean => d.clean
  | .sortedValue => d.sortedValue
  | .sortedIndex => d.sortedIndex
  | .gathered => d.gathered
  | .total => d.total
  | .guardedTotal => d.guardedTotal
  | .normalized => d.normalized
  | .weighted => d.weighted
  | .scattered => d.scattered
  | .out => "out"

def Slot.width : Slot → Nat
  | .nan => 1
  | .gathered | .normalized | .weighted => 1536
  | .total | .guardedTotal => 256
  | _ => 32768

def Bounds (withBias : Bool) (d : Scratch) (b : RegionName→Nat) : Prop :=
  ∀ k : Slot, k ≠ .expertBias ∨ withBias = Bool.true → k.width ≤ b (k.region d)

def Slot.window (d : Scratch) (key : Slot) : Window := (key.region d,key.width)

theorem plain_regions (side : Bool) : Function.Injective (Slot.region (plainScratch side)) := by
  cases side <;> intro x y h <;> cases x <;> cases y <;> first | rfl | contradiction

theorem biased_regions (side : Bool) : Function.Injective (Slot.region (biasedScratch side)) := by
  cases side <;> intro x y h <;> cases x <;> cases y <;> first | rfl | contradiction

def Agreement {α : Type} (d e : Scratch) (known : List Slot) (s t : State α) : Prop :=
  ∀ k, k∈known → Agree k.width s t (k.region d) (k.region e)

structure Schedule {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName→Nat)
    (d e : Scratch) (original candidate : List ComputeStmt) (writes known : List Slot) (s t : State α) where
  left : State α
  right : State α
  leftTrace : Trace M bounds original s left
  rightTrace : Trace M bounds candidate t right
  leftFrame : Frames (writes.map (Slot.window d)) s left
  rightFrame : Frames (writes.map (Slot.window e)) t right
  knownEqual : Agreement d e known left right

def Schedule.empty {α : Type} [Inhabited α] (M : Algebra α) (b : RegionName→Nat)
    (d e : Scratch) (s t : State α) (words : Agree 32768 s t "input0" "input0") :
    Schedule M b d e [] [] [] [.input] s t where
  left := s
  right := t
  leftTrace := ⟨by simp [run], by simp [Safety.traceSafeList]⟩
  rightTrace := ⟨by simp [run], by simp [Safety.traceSafeList]⟩
  leftFrame := fun _ _ _=>rfl
  rightFrame := fun _ _ _=>rfl
  knownEqual k member := by
    simp only [List.mem_singleton] at member
    subst k
    exact words

def Schedule.add {α : Type} [Inhabited α] {M : Algebra α} {b : RegionName→Nat}
    {d e : Scratch} {lc rc lp rp : List ComputeStmt} {written known : List Slot} {s t : State α}
    (prev : Schedule M b d e lc rc written known s t)
    (dNames : Function.Injective (Slot.region d)) (eNames : Function.Injective (Slot.region e))
    (k : Slot)
    (w : SharedWrite M b lp rp (k.region d) (k.region e) k.width prev.left prev.right) :
    Schedule M b d e (lc++lp) (rc++rp) (written++[k]) (k::known) s t where
  left := w.left
  right := w.right
  leftTrace := prev.leftTrace.concat w.leftTrace
  rightTrace := prev.rightTrace.concat w.rightTrace
  leftFrame := by simpa only [List.map_append,List.map_singleton,Slot.window] using
    prev.leftFrame.append w.leftFrame
  rightFrame := by simpa only [List.map_append,List.map_singleton,Slot.window] using
    prev.rightFrame.append w.rightFrame
  knownEqual target member := by
    by_cases h : target=k
    · subst target
      exact w.writeAgreement
    · have before : target∈known := (List.mem_cons.mp member).resolve_left h
      exact w.unchanged _ _ (fun same=>h (dNames same)) (fun same=>h (eNames same)) _
        (prev.knownEqual target before)

theorem agreement_single {α : Type} {d e : Scratch} {s t : State α} {key : Slot} :
    Agreement d e [key] s t ↔ Agree key.width s t (key.region d) (key.region e) := by
  constructor
  · intro w
    exact w key (by simp)
  · intro w k member
    simp only [List.mem_singleton] at member
    subst k
    exact w

#axiomsClean plain_regions
#axiomsClean biased_regions
#axiomsClean Schedule.add
end
end VeriTile.Triton.FP.RouterScratch
