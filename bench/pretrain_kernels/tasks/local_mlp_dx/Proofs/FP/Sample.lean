import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Source

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 9000000

def activationInput (i : Nat) : FP.Value .bf16 := if i=0 then one16 else zero16
def rawGate (i : Nat) : FP.Value .bf16 :=
  if i=0 then gateParameter else if i=1 then gateNext else zero16
def rawUp (i : Nat) : FP.Value .bf16 :=
  if i=0 then upParameter else if i=1 then upNext else zero16
def rawDown (i : Nat) : FP.Value .bf16 := if i=0 then upstreamParameter else zero16

def initialState : State Carrier where
  mem := fun r i => Cell.mk .bf16 (value16
      (if r="input0" ∨ r="input1" then activationInput i
       else if r="parameter0" then rawGate i
       else if r="parameter1" then rawUp i
       else if r="parameter2" then rawDown i
       else zero16))
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

theorem initial_activation (i : Nat) : (initialState.mem "input0" i).read .bf16=value16 (activationInput i) := rfl
theorem initial_upstream (i : Nat) : (initialState.mem "input1" i).read .bf16=value16 (activationInput i) := rfl
theorem initial_gate (i : Nat) : (initialState.mem "parameter0" i).read .bf16=value16 (rawGate i) := rfl
theorem initial_up (i : Nat) : (initialState.mem "parameter1" i).read .bf16=value16 (rawUp i) := rfl
theorem initial_down (i : Nat) : (initialState.mem "parameter2" i).read .bf16=value16 (rawDown i) := rfl

theorem matrix_observation {rows cols : Nat} (region : RegionName)
    (values : TileIndex [rows,cols] → Cell Carrier) (s : State Carrier) (r : Fin rows) (c : Fin cols) :
    ((TileShape.allIndices [rows,cols]).foldl
      (fun t j=>t.write region (j.1.val*cols+j.2.1.val) (values j)) s).mem
        region (r.val*cols+c.val)=values (r,c,PUnit.unit) := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.read [rows,cols] region values s (r,c,PUnit.unit)

theorem dot_word {m k n : Nat} (rest : Algebra Carrier)
    (a : Values Carrier .bf16 [m,k]) (b : Values Carrier .bf16 [k,n])
    (row : Fin m) (col : Fin n) (x y : Fin k → FP.Value .bf16)
    (av : ∀ j, a (row,j,PUnit.unit)=value16 (x j))
    (bv : ∀ j, b (j,col,PUnit.unit)=value16 (y j)) :
    dot (witnessRest rest) a b (row,col,PUnit.unit)=value32 (wordDot k x y) :=
  ordered_words (witnessRest rest) a b row col _ _ av bv

theorem scaled_words (rest : Algebra Carrier) (x : FP.Value .bf16) :
    (profile (witnessRest rest)).cast none .bf16 .bf16
      ((profile (witnessRest rest)).binary none .bf16 .mul (value16 x)
        ((profile (witnessRest rest)).cast none .real .bf16
          ((profile (witnessRest rest)).literal none .real 0.02)))=value16 (weigh x) := by
  have lit : (profile (witnessRest rest)).literal none .real 0.02=value32 weightScale := by
    norm_num [profile,model,base,VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph.model,
      VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.model,
      VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
      VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
      VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word,witnessRest]
  rw [lit]
  rfl

theorem sigmoid_gate (rest : Algebra Carrier) (p : Option ComputeDType) :
    (profile (witnessRest rest)).unary p .sigmoid (value32 positiveGate32)=value32 one32 := by
  change sampledSigmoid rest p (value32 positiveGate32)=_
  unfold sampledSigmoid
  rw [if_pos (show (value32 positiveGate32).2=positiveGate32 from rfl), saturated_word]

theorem sigmoid_zero (rest : Algebra Carrier) (p : Option ComputeDType) :
    (profile (witnessRest rest)).unary p .sigmoid (value32 zero32)=value32 half := by
  change sampledSigmoid rest p (value32 zero32)=_
  simp only [sampledSigmoid]
  change (if zero32=positiveGate32 then _ else if zero32=zero32 then _ else _)=_
  simp only [if_neg (show zero32≠positiveGate32 by decide +kernel),if_pos rfl]
  exact congrArg value32 (by decide +kernel)

#axiomsClean dot_word
#axiomsClean scaled_words
#axiomsClean sigmoid_gate
#axiomsClean sigmoid_zero

end
end VeriTile.Triton.FP.MLPBackwardDX
