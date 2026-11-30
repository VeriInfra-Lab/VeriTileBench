import bench.bug_detection.tasks.attn_qknorm_wrong_dim.Kernels
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.GenericReadback

namespace VeriTile.Triton.FP.QKNormDimension
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 8000000

def originalSource (heads seq depth : Nat) : ComputeKernel :=
  let q_ptr : RegionName := "q"
  let k_ptr : RegionName := "k"
  let v_ptr : RegionName := "v"
  let qw_ptr : RegionName := "qw"
  let kw_ptr : RegionName := "kw"
  let out_ptr : RegionName := "out"
  triton {
    r = tl.arange($(seq))
    j = tl.arange($(seq))
    h = tl.arange($(depth))
    scale = tl.extra.cuda.libdevice.pow(128.0, -0.5).to(tl.float32)
    for head in range($(heads)) {
      kv = head // $(1)
      q = tl.load($(q_ptr) + (head * $(seq) + r[:, None]) * $(depth) + h[None, :], dtype=tl.bfloat16)
      q = q.to(tl.float32)
      qw = tl.load($(qw_ptr) + h, dtype=tl.float32)
      qvar = tl.sum(q * q, axis=1, keep_dims=true) / $(depth)
      q = (q * tl.rsqrt(qvar + 0.000001) * qw).to(tl.bfloat16)
      k = tl.load($(k_ptr) + (kv * $(seq) + j[None, :]) * $(depth) + h[:, None], dtype=tl.bfloat16)
      k = k.to(tl.float32)
      kw = tl.load($(kw_ptr) + h, dtype=tl.float32)
      kvar = tl.sum(k * k, axis=0, keep_dims=true) / $(depth)
      k = (k * tl.rsqrt(kvar + 0.000001) * kw[:, None]).to(tl.bfloat16)
      s = tl.dot(q, k)
      s = s.to(tl.bfloat16)
      s = s.to(tl.float32) * scale
      blocked = j[None, :] > r[:, None]
      s = s + tl.where(blocked, -inf, 0.0)
      s = s.to(tl.float32)
      s = s - tl.max(s, axis=1, keep_dims=true)
      e = tl.exp(s)
      p = e / tl.sum(e, axis=1, keep_dims=true)
      p = p.to(tl.bfloat16)
      v = tl.load($(v_ptr) + (kv * $(seq) + j[:, None]) * $(depth) + h[None, :], dtype=tl.bfloat16)
      y = tl.dot(p, v).to(tl.bfloat16)
      tl.store($(out_ptr) + (r[:, None] * $(heads) + head) * $(depth) + h[None, :], y)
    }
  }

def candidateSource (heads seq depth : Nat) : ComputeKernel :=
  let q_ptr : RegionName := "q"
  let k_ptr : RegionName := "k"
  let v_ptr : RegionName := "v"
  let qw_ptr : RegionName := "qw"
  let kw_ptr : RegionName := "kw"
  let out_ptr : RegionName := "out"
  triton {
    r = tl.arange($(seq))
    j = tl.arange($(seq))
    h = tl.arange($(depth))
    scale = tl.extra.cuda.libdevice.pow(128.0, -0.5).to(tl.float32)
    for head in range($(heads)) {
      kv = head // $(1)
      q = tl.load($(q_ptr) + (head * $(seq) + r[:, None]) * $(depth) + h[None, :], dtype=tl.bfloat16)
      q = q.to(tl.float32)
      qw = tl.load($(qw_ptr) + h, dtype=tl.float32)
      allh = tl.arange($(heads*depth))
      allq = tl.load($(q_ptr) + ((allh[None, :] // $(depth)) * $(seq) + r[:, None]) * $(depth) + allh[None, :] % $(depth), dtype=tl.bfloat16)
      allq = allq.to(tl.float32)
      qvar = tl.sum(allq * allq, axis=1, keep_dims=true) / $((heads * depth : Nat))
      q = (q * tl.rsqrt(qvar + 0.000001) * qw).to(tl.bfloat16)
      k = tl.load($(k_ptr) + (kv * $(seq) + j[None, :]) * $(depth) + h[:, None], dtype=tl.bfloat16)
      k = k.to(tl.float32)
      kw = tl.load($(kw_ptr) + h, dtype=tl.float32)
      allk = tl.load($(k_ptr) + ((allh[:, None] // $(depth)) * $(seq) + j[None, :]) * $(depth) + allh[:, None] % $(depth), dtype=tl.bfloat16)
      allk = allk.to(tl.float32)
      kvar = tl.sum(allk * allk, axis=0, keep_dims=true) / $((heads * depth : Nat))
      k = (k * tl.rsqrt(kvar + 0.000001) * kw[:, None]).to(tl.bfloat16)
      s = tl.dot(q, k)
      s = s.to(tl.bfloat16)
      s = s.to(tl.float32) * scale
      blocked = j[None, :] > r[:, None]
      s = s + tl.where(blocked, -inf, 0.0)
      s = s.to(tl.float32)
      s = s - tl.max(s, axis=1, keep_dims=true)
      e = tl.exp(s)
      p = e / tl.sum(e, axis=1, keep_dims=true)
      p = p.to(tl.bfloat16)
      v = tl.load($(v_ptr) + (kv * $(seq) + j[:, None]) * $(depth) + h[None, :], dtype=tl.bfloat16)
      y = tl.dot(p, v).to(tl.bfloat16)
      tl.store($(out_ptr) + (r[:, None] * $(heads) + head) * $(depth) + h[None, :], y)
    }
  }


def source (candidate : Bool) (heads seq depth : Nat) :=
  if candidate then candidateSource heads seq depth else originalSource heads seq depth

theorem original_source :
    VeriTile.Bench.BugDetection.attn_qknorm_wrong_dim.Kernels.original=source Bool.false 16 16 128 := rfl

theorem candidate_source :
    VeriTile.Bench.BugDetection.attn_qknorm_wrong_dim.Kernels.candidate=source Bool.true 16 16 128 := rfl

def headBody (candidate : Bool) (heads seq depth : Nat) :=
  match (source candidate heads seq depth).surfaceBody[4]? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

def queryCode (candidate : Bool) (heads seq depth : Nat) :=
  (headBody candidate heads seq depth).take (if candidate then 9 else 6)

def keyCode (candidate : Bool) (heads seq depth : Nat) :=
  ((headBody candidate heads seq depth).drop (if candidate then 9 else 6)).take (if candidate then 7 else 5)

def attentionCode (heads seq depth : Nat) := (Generic.body Bool.false heads seq depth).drop 3

theorem source_code (candidate : Bool) (heads seq depth : Nat) :
    (source candidate heads seq depth).surfaceBody=(Generic.setupSource seq depth).surfaceBody ++
      [.forRangeDyn "head" (.constNat 0) (.constNat heads) (.constNat 1) (headBody candidate heads seq depth)] := by
  cases candidate <;> rfl

theorem head_code (candidate : Bool) (heads seq depth : Nat) :
    headBody candidate heads seq depth=queryCode candidate heads seq depth ++
      (keyCode candidate heads seq depth ++ attentionCode heads seq depth) := by
  cases candidate <;> rfl

#axiomsClean original_source
#axiomsClean candidate_source
#axiomsClean source_code
#axiomsClean head_code
end
end VeriTile.Triton.FP.QKNormDimension
