import bench.bug_detection.tasks.moe__s16.Proofs.FP.ScoreWords
import bench.bug_detection.tasks.moe__s16.Proofs.FP.RouteLoop
import bench.bug_detection.tasks.moe__s16.Proofs.FP.ProbabilityWords
import bench.bug_detection.tasks.moe__s16.Proofs.FP.Token
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (profile)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 8500000

structure Fits (tokens : Nat) (b : RegionName→Nat) : Prop where
  input : tokens*2048≤b "x"
  router : 262144≤b "router"
  gate : 167772160≤b "gate"
  up : 167772160≤b "up"
  down : 167772160≤b "down"
  sharedGate : 1048576≤b "shared_gate"
  sharedUp : 1048576≤b "shared_up"
  sharedDown : 1048576≤b "shared_down"
  out : tokens*2048≤b "out"
  index : tokens*6≤b "route_index"
  score : tokens*6≤b "route_score"
  probability : tokens*6≤b "route_prob"
  packedIndex : tokens≤b "packed_token"
  packedWeight : tokens≤b "packed_weight"

theorem moepack_prefix (rest : Algebra Carrier) (tokens : Nat) (nonempty : 0<tokens)
    (b : RegionName→Nat) (bound : Fits tokens b) (s : State Carrier) (original : SampleMemory s.mem) :
    ∃ t, Trace (profile rest) b (prefixCode tokens) s t ∧ Axes tokens t ∧
      t.regs .bf16 [tokens,2048] "x"=some (xValues tokens t.mem) ∧ SampleMemory t.mem ∧ RouteCells tokens (value32 routeWeight) t.mem ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 zero16) := by
  let M := profile rest
  let setup := setupStage M tokens s
  have first : Trace M b (setupCode tokens) s setup.val :=
    ⟨setup.property,setup_safe M tokens b s⟩
  have axes := setup_axes M tokens s
  have typed : SampleMemory setup.val.mem := by rw [setup_memory]; exact original
  let score := scoreStage rest tokens setup.val axes
  have second : Trace M b (scoreCode tokens) setup.val score.val :=
    ⟨score.property,score_safe rest tokens b bound.input bound.router setup.val axes⟩
  have unchanged : SampleMemory score.val.mem := by rw [score_memory]; exact typed
  have ready := score_registers rest tokens setup.val axes
  rw [initial_scores rest tokens setup.val.mem typed] at ready
  obtain ⟨routed,ran,safe,after,routes,sample⟩ :=
    run_routing tokens rest b bound.index bound.score score.val ready unchanged
  have third : Trace M b [routingStmt tokens] score.val routed := ⟨ran,safe⟩
  let finish := probabilityState M tokens routed
  have fourth : Trace M b (probabilityCode tokens) routed finish :=
    ⟨probability_run M tokens routed after.axes, probability_safe M tokens b
      bound.score bound.probability bound.out routed after.axes⟩
  have fourthAxes := probability_axes M tokens routed after.axes
  refine ⟨finish,?_,fourthAxes,?_,?_,?_,?_⟩
  · rw [prefix_parts]
    exact ((first.concat second).concat third).concat fourth
  · have observed : xValues tokens finish.mem=xValues tokens routed.mem := by
      funext i
      exact congrArg (Cell.read .bf16) (probability_frame M tokens routed "x"
        (i.1.val*2048+i.2.1.val) (by decide) (by decide))
    rw [observed]
    simpa [finish,probabilityState,weightRegs,MoETopKRenorm.matrixScatter,State.scatter_regs,State.setReg] using after.x
  · apply preserve_inputs routed.mem _ sample
    intro r i present
    have untouched : r≠"out" ∧ r≠"route_prob" := by
      simp [inputRegions] at present
      rcases present with h|h|h|h|h|h|h|h <;> subst r <;> decide
    exact probability_frame M tokens routed r i untouched.1 untouched.2
  · constructor
    · intro row hr slot hs
      rw [probability_frame M tokens routed "route_index" _ (by decide) (by decide)]
      exact routes.index ⟨row,hr⟩ slot hs
    · intro row hr slot hs
      exact probability_written rest tokens routed routes ⟨row,hr⟩ ⟨slot,hs⟩
  · have written := probability_zero_written rest tokens routed (⟨0,nonempty⟩ : Fin tokens) (0:Fin 2048)
    exact written

#axiomsClean moepack_prefix
end
end VeriTile.Triton.FP.MoEPacked
