import bench.examples.FusedLayerNorm.Proofs.BoundedExactSingle
import bench.examples.FusedLayerNorm.Proofs.RoundedCountWrap
import bench.support.FP.Rounded.StrictLaunches
import VeriTile.Meta.Disprove
namespace VeriTile.Bench.Examples.FusedLayerNorm.RoundedFP
open VeriTile Triton FP.Structural RoundedExt
open VeriTile.Bench.Examples.FusedLayerNorm.Kernels
open RoundedExt.Single (back plans)
open scoped VeriTile.Spec
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 32000
set_option linter.unusedSimpArgs false

private def vals : (IO.FP.io Ext count 1 1).Inputs :=
  Fin.cases (fun _=>Ext.fin 1)
    (Fin.cases (fun _=>Ext.fin 1) (Fin.cases (fun _=>Ext.fin 0) (fun z=>z.elim0)))
private def bounds (r : RegionName) : Nat :=
  if r="x" ∨ r="gamma" ∨ r="beta" ∨ r="y" then count else 0
private def initial : State Ext :=
  {mem:=fun r _=>.mk .real (.fin (if r="beta" then 0 else 1)),regs:=fun _ _ _=>none,pids:=fun _=>0,
    numPids:=fun _=>1,undef:=fun d _ _=>defaultValue d}
private def g : LaunchProgram := {pids:=fun _=>0}
private abbrev left := twoPassLayerNormKernel "x" "gamma" "beta" "y" count 1 1
private abbrev right := fusedLayerNormKernel "x" "gamma" "beta" "y" count 1 1

private theorem input_standard : StandardInputs (IO.FP.io Ext count 1 1) vals := by
  intro k j a;change Fin 3 at k;fin_cases k
  · exact ⟨1,rfl,by norm_num [standardBound]⟩
  · exact ⟨1,rfl,by norm_num [standardBound]⟩
  · exact ⟨0,rfl,by norm_num [standardBound]⟩
private theorem input_bounds : (IO.FP.io Ext count 1 1).InBounds bounds vals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r h
    change r∉(["x","gamma","beta","y"]:List RegionName) at h
    simp [bounds,show r≠"x" from fun e=>h (by simp [e]),
      show r≠"gamma" from fun e=>h (by simp [e]),show r≠"beta" from fun e=>h (by simp [e]),
      show r≠"y" from fun e=>h (by simp [e])]
  · intro k j a;change Fin 3 at k;fin_cases k
    all_goals change TileShape.linearIndex [count] j<count
    all_goals simpa [TileShape.linearIndex,TileShape.product] using j.1.isLt
  · intro k j a;change Fin 1 at k;fin_cases k
    change TileShape.linearIndex [count] j<count
    simpa [TileShape.linearIndex,TileShape.product] using j.1.isLt
  · intro k;exact k.elim0
private theorem input_cells : (IO.FP.io Ext count 1 1).InputCells vals initial := by
  intro k j a;change Fin 3 at k;fin_cases k <;> rfl

private theorem actual_left : ∃ t w, exec back left (g.on left back |>.initial initial)=some t ∧
    t.mem "y" 0=Cell.mk .bf16 (.fin w) ∧ w≠0 := by
  obtain ⟨t,w,ran,values,nz⟩:=twopass_nonzero count 1 rfl (g.on left back |>.initial initial) rfl
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
  exact ⟨t,w,ran,values ⟨0,count_pos⟩,nz⟩
private theorem actual_right : ∃ t, exec back right (g.on right back |>.initial initial)=some t ∧
    TraceSafe back bounds right (g.on right back |>.initial initial) ∧
    t.mem "y" 0=Cell.mk .bf16 (.fin 0) := by
  obtain ⟨t,ran,safe,values⟩:=fused_zero count 1 count_pos count_wrap (g.on right back |>.initial initial) rfl
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) bounds (by simp [bounds])
    (fun i=>by simpa [bounds] using i.isLt) (fun i=>by simpa [bounds] using i.isLt)
    (fun i=>by simpa [bounds] using i.isLt)
  exact ⟨t,ran,safe,values ⟨0,count_pos⟩⟩
private theorem safe_left : TraceSafe back bounds left (g.on left back |>.initial initial) :=
  twopass_safe count 1 _ bounds rfl (fun i=>by simpa [bounds] using i.isLt)
    (fun i=>by simpa [bounds] using i.isLt) (fun i=>by simpa [bounds] using i.isLt)
    (fun i=>by simpa [bounds] using i.isLt)

/-- The current formal public shape contract permits count exceeding uint64;
this witness is about that contract and does not assert GPU feasibility. -/
theorem strong_counterexample : ((original count 1 1).pair (candidate count 1 1)).Inequivalent := by
  obtain ⟨a,w,ar,ac,nz⟩:=actual_left
  obtain ⟨b,br,bs,bc⟩:=actual_right
  let order := [(left,g)]
  have serial : Serialization ((original count 1 1).launches vals) order :=
    (RoundedKernelPair.serialization_one_program _ _ _).mpr rfl
  refine ⟨nearestExactSingle,nearestExactSingle_admitsTable,plans,vals,count_pos,input_standard,bounds,initial,
    input_bounds,input_cells,order,serial,?_,a,?_,?_⟩
  · exact ⟨safe_left,by intros;trivial⟩
  · change (exec back left (g.on left back |>.initial initial)).bind some=some a
    rw [ar];rfl
  · intro ys hs
    have e : ys=[(right,g)] := (RoundedKernelPair.serialization_one_program _ _ _).mp hs
    subst ys
    refine ⟨⟨bs,by intros;trivial⟩,b,?_,(0:Fin 1),(⟨0,count_pos⟩,()),trivial,?_⟩
    · change (exec back right (g.on right back |>.initial initial)).bind some=some b
      rw [br];rfl
    · change mapCell id (a.mem "y" 0) ≠ mapCell id (b.mem "y" 0)
      rw [ac,bc]
      intro h
      have q:=congrArg (fun c : Cell Ext=>c.read .bf16) h
      change Ext.fin w = Ext.fin 0 at q
      exact nz (Ext.fin.inj q)

refutation inequivalence (R : Rules) : original count 1 1 ≡[R] candidate count 1 1 := by
  intro claim
  exact RoundedKernelPair.refutes R strong_counterexample claim

#axiomsClean strong_counterexample
#axiomsClean inequivalence
end
end VeriTile.Bench.Examples.FusedLayerNorm.RoundedFP
