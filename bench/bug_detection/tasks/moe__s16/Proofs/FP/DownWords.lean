import bench.bug_detection.tasks.moe__s16.Proofs.FP.Down
import bench.bug_detection.tasks.moe__s16.Proofs.FP.GateWords
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (profile p32 half16 singleWord sparse_dot)
open VeriTile.Triton.FP.OnlineSoftmax (dot16)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 10000000

def actSeed (packed : Bool) (expert : Nat) :=
  if expert=0 then (if packed then weightActivation half16 else half16) else zero16

def downSeed (expert : Nat) := if expert=0 then downWord else zero16

def resultWord (packed : Bool) := if packed then candidateResult else originalResult

def beforeExpert (packed : Bool) (expert : Nat) :=
  if expert=0 then zero16 else resultWord packed

theorem exact_scale (rest : Algebra Carrier) (a : FP.Value .bf16) :
    scaledLane (profile rest) (value16 a) (value32 routeWeight)=value16 (weightActivation a) := rfl

theorem kept_weight (rest : Algebra Carrier) :
    (profile rest).fp32Load (value32 routeWeight)=value32 routeWeight := rfl

theorem activation_weighted_word (rest : Algebra Carrier) (tokens expert : Nat)
    (data : Values Carrier .bf16 [tokens,640]) (w : Values Carrier .real [tokens,1])
    (r : Fin tokens) (c : Fin 640)
    (actual : data (r,c,PUnit.unit)=value16 (singleWord (actSeed Bool.false expert) c.val))
    (weight : w (r,0,PUnit.unit)=value32 routeWeight) :
    weightedTile (profile rest) tokens data w (r,c,PUnit.unit)=
      value16 (singleWord (actSeed Bool.true expert) c.val) := by
  unfold weightedTile
  rw [actual,weight,exact_scale]
  by_cases active : expert=0 <;> by_cases nonzero : c.val=0 <;>
    simp [actSeed,active,nonzero,singleWord,no_contribution]

private theorem down_lane_word (mem : RegionName→Nat→Cell Carrier)
    (sample : SampleMemory mem) (expert : Nat) (j : Fin 640) :
    downMatrix mem expert (j,0,PUnit.unit)=value16 (singleWord (downSeed expert) j.val) := by
  have coincide : expert*1310720+j.val=0 ↔ expert=0 ∧ j.val=0 := by omega
  simp only [downMatrix,show ((0:Fin 2048).val)=0 from rfl,Nat.zero_mul,Nat.add_zero,
    sample.down,MoETopKRenorm.read_word,singleWord,coincide,downSeed]
  by_cases a : expert=0 <;> by_cases b : j.val=0 <;> simp [a,b]

private theorem raw_down_word (rest : Algebra Carrier) (packed : Bool) (tokens expert : Nat)
    (mem : RegionName→Nat→Cell Carrier) (sample : SampleMemory mem)
    (act : Values Carrier .bf16 [tokens,640]) (row : Fin tokens)
    (word : ∀ lane : Fin 640, act (row,lane,PUnit.unit)=value16 (singleWord (actSeed packed expert) lane.val)) :
    castDot (profile rest) (dot16 rest) act (downMatrix mem expert) (row,0,PUnit.unit) =
      value16 (singleDown (actSeed packed expert) (downSeed expert)) := by
  have raw := ordered_words rest act (downMatrix mem expert) row (0:Fin 2048)
    (fun j=>singleWord (actSeed packed expert) j.val) (fun j=>singleWord (downSeed expert) j.val)
    word (down_lane_word mem sample expert)
  change dot16 rest act (downMatrix mem expert) (row,0,PUnit.unit)=_ at raw
  change (profile rest).cast none .fp32 .bf16 (dot16 rest act (downMatrix mem expert) (row,0,PUnit.unit))=_
  rw [raw]
  rfl

private theorem down_zero : singleDown zero16 zero16=zero16 := by
  unfold singleDown
  rw [sparse_dot 639 zero16 zero16 zero32 (by decide +kernel) (by decide +kernel)]
  exact narrow_zero

theorem expert_contribution_word (rest : Algebra Carrier) (packed : Bool) (tokens expert : Nat)
    (s : State Carrier) (sample : SampleMemory s.mem)
    (act : Values Carrier .bf16 [tokens,640]) (w : Values Carrier .real [tokens,1]) (row : Fin tokens)
    (word : ∀ lane : Fin 640, act (row,lane,PUnit.unit)=value16 (singleWord (actSeed packed expert) lane.val))
    (weight : w (row,0,PUnit.unit)=value32 routeWeight) :
    downContribution (profile rest) (dot16 rest) packed tokens expert act w s (row,0,PUnit.unit) =
      value16 (if expert=0 then resultWord packed else zero16) := by
  have raw := raw_down_word rest packed tokens expert s.mem sample act row word
  cases packed
  · change scaledLane (profile rest) (castDot (profile rest) (dot16 rest) act (downMatrix s.mem expert) (row,0,PUnit.unit))
      (w (row,0,PUnit.unit))=_
    rw [raw,weight,exact_scale]
    by_cases active : expert=0
    · simp [actSeed,downSeed,active,resultWord,late_weight]
    · simp [actSeed,downSeed,active,down_zero,no_contribution]
  · change castDot (profile rest) (dot16 rest) act (downMatrix s.mem expert) (row,0,PUnit.unit)=_
    rw [raw]
    by_cases active : expert=0
    · simp [actSeed,downSeed,active,resultWord,early_weight]
    · simp [actSeed,downSeed,active,down_zero]

theorem exact_accum (rest : Algebra Carrier) (packed : Bool) (expert : Nat) :
    addOutput (profile rest) (value16 (beforeExpert packed expert))
      (value16 (if expert=0 then resultWord packed else zero16)) =
      value16 (beforeExpert packed (expert+1)) := by
  have add (a b : FP.Value .bf16) :
      addOutput (profile rest) (value16 a) (value16 b) =
        value16 (FP.add .ieeeValue a b) := rfl
  rw [add]
  by_cases active : expert=0 <;> cases packed <;>
    simp [beforeExpert,resultWord,active] <;> exact congrArg value16 (by decide +kernel)

#axiomsClean expert_contribution_word
#axiomsClean exact_accum
end
end VeriTile.Triton.FP.MoEPacked
