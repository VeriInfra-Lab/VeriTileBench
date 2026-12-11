import bench.examples.Welford.Proofs.BoundedExactSingle
import bench.examples.Welford.Proofs.RoundedCountWrap
import bench.support.FP.Rounded.StrictLaunches
import VeriTile.Meta.Disprove
namespace VeriTile.Bench.Examples.Welford.RoundedFP
open VeriTile Triton FP.Structural RoundedExt
open VeriTile.Bench.Examples.Welford.Kernels
open RoundedExt.Single (back plans)
open scoped VeriTile.Spec
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

/-- A public formal shape, not a claim that a real device accepts such a tile:
the current public admissible predicate does not impose a uint64 limit. -/
def wrappedCount : Nat := 2^64

private def vals : (IO.FP.io Ext wrappedCount 1).Inputs := fun k _=>by
  have eq : k=(0:Fin 1) := Fin.eq_zero k
  subst k
  exact Ext.fin 1
private def bounds (r : RegionName) : Nat :=
  if r="x" then wrappedCount else if r="mean" ∨ r="variance" then 1 else 0
private def initial : State Ext :=
  {mem:=fun _ _=>.mk .real (.fin 1),regs:=fun _ _ _=>none,pids:=fun _=>0,
    numPids:=fun _=>1,undef:=fun d _ _=>defaultValue d}
private def g : LaunchProgram := {pids:=fun _=>0}
private abbrev left:=twopassWelfordKernel "x" "mean" "variance" wrappedCount 1
private abbrev right:=onlineWelfordKernel "x" "mean" "variance" wrappedCount 1

private theorem positive : 0<wrappedCount := by unfold wrappedCount; positivity
private theorem wrap : wrappedCount % 2^64=0 := Nat.mod_self _
private theorem input_standard : StandardInputs (IO.FP.io Ext wrappedCount 1) vals := by
  intro k j a;change Fin 1 at k;have e:=Fin.eq_zero k;subst k
  exact ⟨1,rfl,by norm_num [standardBound]⟩
private theorem input_bounds : (IO.FP.io Ext wrappedCount 1).InBounds bounds vals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r h
    change r∉(["x","mean","variance"]:List RegionName) at h
    simp [bounds,show r≠"x" from fun e=>h (by simp [e]),
      show r≠"mean" from fun e=>h (by simp [e]),show r≠"variance" from fun e=>h (by simp [e])]
  · intro k j a;change Fin 1 at k;have e:=Fin.eq_zero k;subst k
    change TileShape.linearIndex [wrappedCount] j<wrappedCount
    simpa [TileShape.linearIndex,TileShape.product] using j.1.isLt
  · intro k j a;change Fin 2 at k;fin_cases k
    all_goals change TileShape.linearIndex [1] j<1
    all_goals simpa [TileShape.linearIndex,TileShape.product] using j.1.isLt
  · intro k;exact k.elim0
private theorem input_cells : (IO.FP.io Ext wrappedCount 1).InputCells vals initial := by
  intro k j a;change Fin 1 at k;have e:=Fin.eq_zero k;subst k;rfl

private theorem actual_left : ∃ t, exec back left (g.on left back |>.initial initial)=some t ∧
    t.mem "mean" 0=Cell.mk .bf16 .posInf :=
  twopass_wrap wrappedCount 1 positive wrap _ (fun _=>rfl)
private theorem actual_right : ∃ t, exec back right (g.on right back |>.initial initial)=some t ∧
    TraceSafe back bounds right (g.on right back |>.initial initial)∧
    t.mem "mean" 0=Cell.mk .bf16 (.fin 1) :=
  online_ones wrappedCount 1 positive _ rfl (fun _=>rfl) bounds (by simp [bounds]) (by decide) (by decide)
private theorem safe_left : TraceSafe back bounds left (g.on left back |>.initial initial) :=
  twopass_safe wrappedCount 1 _ bounds rfl (fun i=>by simpa [bounds] using i.isLt) (by decide) (by decide)

theorem strong_counterexample : ((original wrappedCount 1).pair (candidate wrappedCount 1)).Inequivalent := by
  obtain ⟨a,ar,ac⟩:=actual_left
  obtain ⟨b,br,bs,bc⟩:=actual_right
  let order := [(left,g)]
  have serial : Serialization ((original wrappedCount 1).launches vals) order :=
    (RoundedKernelPair.serialization_one_program _ _ _).mpr rfl
  refine ⟨nearestExactSingle,nearestExactSingle_admitsTable,plans,vals,positive,input_standard,bounds,initial,
    input_bounds,input_cells,order,serial,?_,a,?_,?_⟩
  · exact ⟨safe_left,by intros;trivial⟩
  · change (exec back left (g.on left back |>.initial initial)).bind some=some a
    rw [ar];rfl
  · intro ys hs
    have e : ys=[(right,g)] := (RoundedKernelPair.serialization_one_program _ _ _).mp hs
    subst ys
    refine ⟨⟨bs,by intros;trivial⟩,b,?_,(0:Fin 2),(0,()),trivial,?_⟩
    · change (exec back right (g.on right back |>.initial initial)).bind some=some b
      rw [br];rfl
    · change mapCell id (a.mem "mean" 0) ≠ mapCell id (b.mem "mean" 0)
      rw [ac,bc]
      intro h
      have q:=congrArg (fun c : Cell Ext=>c.read .bf16) h
      change Ext.posInf = Ext.fin 1 at q
      cases q

refutation inequivalence (R : Rules) : original wrappedCount 1 ≡[R] candidate wrappedCount 1 := by
  intro claim
  exact RoundedKernelPair.refutes R strong_counterexample claim

#axiomsClean strong_counterexample
#axiomsClean inequivalence
end
end VeriTile.Bench.Examples.Welford.RoundedFP
