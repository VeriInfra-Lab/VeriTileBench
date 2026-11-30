import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.Inputs
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.DotWords

namespace VeriTile.Triton.FP.MoETopKRenorm
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.OnlineSoftmax (dot16)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

def expertLoadCode := expertCode.take 5
def expertActivationCode := (expertCode.drop 5).take 4
def expertFinishCode := expertCode.drop 9

theorem expert_split : expertCode=expertLoadCode++(expertActivationCode++expertFinishCode) := rfl

def tokenInput (mem : RegionName → Nat → Cell Carrier) (token : Nat) : Values Carrier .bf16 [1,2048] :=
  fun i=>(mem "x" (token*2048+i.2.1.val)).read .bf16

def gateInput (mem : RegionName → Nat → Cell Carrier) (region : RegionName) (expert : Nat) :
    Values Carrier .bf16 [2048,640] :=
  fun i=>(mem region (expert*1310720+i.2.1.val*2048+i.1.val)).read .bf16

def downInput (mem : RegionName → Nat → Cell Carrier) (expert : Nat) : Values Carrier .bf16 [640,2048] :=
  fun i=>(mem "down" (expert*1310720+i.2.1.val*640+i.1.val)).read .bf16

def dotOutput (rest : Algebra Carrier) {a b c : Nat} (x : Values Carrier .bf16 [a,b])
    (y : Values Carrier .bf16 [b,c]) : Values Carrier .bf16 [a,c] :=
  fun i=>(profile rest).cast none .fp32 .bf16 (dot16 rest x y i)

def siluValue (rest : Algebra Carrier) (g : Carrier) : Carrier :=
  let M := profile rest
  let w := M.cast p32 .bf16 .real g
  M.cast none .real .bf16 (M.binary p32 .real .mul w (M.unary p32 .sigmoid w))

def activationValue (rest : Algebra Carrier) (gate up : Carrier) : Carrier :=
  let M := profile rest
  M.cast none .bf16 .bf16 (M.binary p32 .bf16 .mul (siluValue rest gate) up)

def expertActivation (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (token expert : Nat) :
    Values Carrier .bf16 [1,640] :=
  let x := tokenInput mem token
  let g := dotOutput rest x (gateInput mem "gate" expert)
  let u := dotOutput rest x (gateInput mem "up" expert)
  fun i=>activationValue rest (g i) (u i)

def expertValue (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (token expert : Nat) :
    Values Carrier .bf16 [1,2048] :=
  dotOutput rest (expertActivation rest mem token expert) (downInput mem expert)

def outputAfter (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (token expert slot : Nat) :
    Values Carrier .bf16 [1,2048] :=
  let M := profile rest
  let y := expertValue rest mem token expert
  fun i=>
    let w := (mem "route_prob" (token*6+slot)).read .bf16
    let acc := (mem "out" (token*2048+i.2.1.val)).read .bf16
    let weighted := M.cast none .bf16 .bf16 (M.binary p32 .bf16 .mul w (y i))
    M.cast none .bf16 .bf16 (M.binary p32 .bf16 .add acc weighted)

structure Dispatch (s : State Carrier) (token slot : Nat) : Prop where
  tokenIndex : s.regs .nat [] "token"=some (fun _=>token)
  axes : Axes s
  index : s.mem "route_index" (token*6+slot)=Cell.mk .nat slot

structure ExpertInputs (s : State Carrier) (token slot : Nat) : Prop where
  axes : Axes s
  tokenIndex : s.regs .nat [] "token"=some (fun _=>token)
  slotIndex : s.regs .nat [] "slot"=some (fun _=>slot)
  expertIndex : s.regs .nat [] "expert"=some (fun _=>slot)
  routingWeight : s.regs .bf16 [] "weight"=some (fun _=>(s.mem "route_prob" (token*6+slot)).read .bf16)
  input : s.regs .bf16 [1,2048] "xin"=some (tokenInput s.mem token)
  gate : s.regs .bf16 [2048,640] "wg"=some (gateInput s.mem "gate" slot)
  up : s.regs .bf16 [2048,640] "wu"=some (gateInput s.mem "up" slot)

structure ExpertActivated (rest : Algebra Carrier) (s : State Carrier) (token slot : Nat) : Prop where
  axes : Axes s
  tokenIndex : s.regs .nat [] "token"=some (fun _=>token)
  expertIndex : s.regs .nat [] "expert"=some (fun _=>slot)
  routingWeight : s.regs .bf16 [] "weight"=some (fun _=>(s.mem "route_prob" (token*6+slot)).read .bf16)
  activation : s.regs .bf16 [1,640] "act"=some (expertActivation rest s.mem token slot)

end
end VeriTile.Triton.FP.MoETopKRenorm
