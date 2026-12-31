module

public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Tactic.LinearCombination

/-!
# l.generator, helper: the algebra of the reduction to the coarse lattice

In a ring: if `1 = PK + Da + Ξβ` on the joint fields, the differences `δ𝒢`, `δ𝒩` of two pairs are the gauge variation
by `ℳ₁ = -aδ𝒢 + ½aδ𝒢a*𝒟* + Ĩ₀ℳ_c`, `ℳ_c = ℛδ𝒩P + ℳΞ*`, for a solution `ℳ` of the coarse problem. The adjoints
are separate letters (`s`), `H` stands for `½aδ𝒢a*`.
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Generator

variable {A : Type*} [Ring A]

/-- The relations of the joint space. -/
structure JRel (K D Ds a as P X Xs be bs Kc Dc Dcs R Rs I0 I0s dG dN dNs : A) : Prop where
  l1 : (P * K + D * a + X * be) * dG = dG
  r1 : dG * (K * P + as * Ds + bs * Xs) = dG
  n1 : dN * (P * K + D * a + X * be) = dN
  gk : dG * K = -(D * dN)
  kg : K * dG = -(dNs * Ds)
  nd : dN * D = 0
  kd : K * D = 0
  dk : Ds * K = 0
  xk : Xs * K = Kc * be
  kx : K * X = bs * Kc
  di : D * I0 = X * Dc
  id : I0s * Ds = Dcs * Xs
  bd : be * D = Dc * R
  db : Ds * bs = Rs * Dcs
  ad : a * D * dN = dN - I0 * (R * dN)

namespace JRel

variable {K D Ds a as P X Xs be bs Kc Dc Dcs R Rs I0 I0s dG dN dNs : A}

theorem compat1 (h : JRel K D Ds a as P X Xs be bs Kc Dc Dcs R Rs I0 I0s dG dN dNs) :
    -(be * dG * bs) * Kc = Dc * (R * dN * X) := by
  calc -(be * dG * bs) * Kc = -(be * dG * (bs * Kc)) := by noncomm_ring
    _ = -(be * (dG * K) * X) := by rw [← h.kx]; noncomm_ring
    _ = be * D * dN * X := by rw [h.gk]; noncomm_ring
    _ = _ := by rw [h.bd]; noncomm_ring

theorem compat2 (h : JRel K D Ds a as P X Xs be bs Kc Dc Dcs R Rs I0 I0s dG dN dNs) :
    R * dN * X * Dc = 0 := by
  calc R * dN * X * Dc = R * dN * (X * Dc) := by noncomm_ring
    _ = R * (dN * D) * I0 := by rw [← h.di]; noncomm_ring
    _ = 0 := by rw [h.nd]; noncomm_ring

theorem solve2 (h : JRel K D Ds a as P X Xs be bs Kc Dc Dcs R Rs I0 I0s dG dN dNs) {M H : A}
    (hM : M * Kc = R * dN * X) :
    (-(a * dG) + H * Ds + I0 * (R * dN * P + M * Xs)) * K = dN := by
  have e1 : dN * P * K + dN * X * be = dN := by
    have := h.n1
    calc dN * P * K + dN * X * be = dN * (P * K + D * a + X * be) - dN * D * a := by noncomm_ring
      _ = dN := by rw [this, h.nd]; noncomm_ring
  calc (-(a * dG) + H * Ds + I0 * (R * dN * P + M * Xs)) * K
      = -(a * (dG * K)) + H * (Ds * K) + I0 * (R * dN * P * K) + I0 * (M * (Xs * K)) := by noncomm_ring
    _ = a * D * dN + I0 * (R * dN * P * K) + I0 * (M * Kc * be) := by rw [h.gk, h.dk, h.xk]; noncomm_ring
    _ = dN - I0 * (R * dN) + I0 * (R * (dN * P * K + dN * X * be)) := by rw [h.ad, hM]; noncomm_ring
    _ = dN := by rw [e1]; noncomm_ring

theorem solve1 (h : JRel K D Ds a as P X Xs be bs Kc Dc Dcs R Rs I0 I0s dG dN dNs) {M Ms H : A}
    (hM : Dc * M + Ms * Dcs = -(be * dG * bs)) (hH : H + H = a * dG * as) :
    D * (-(a * dG) + H * Ds + I0 * (R * dN * P + M * Xs)) +
      (-(dG * as) + D * H + (P * dNs * Rs + X * Ms) * I0s) * Ds = -dG := by
  have e1 : P * K * dG * (K * P) = 0 := by
    calc P * K * dG * (K * P) = P * K * (dG * K) * P := by noncomm_ring
      _ = -(P * (K * D) * dN * P) := by rw [h.gk]; noncomm_ring
      _ = 0 := by rw [h.kd]; noncomm_ring
  have e2 : D * (I0 * (R * dN * P + M * Xs)) = -(X * be * dG * (K * P)) + X * (Dc * M) * Xs := by
    calc D * (I0 * (R * dN * P + M * Xs)) = D * I0 * (R * dN * P + M * Xs) := by noncomm_ring
      _ = X * (Dc * R) * dN * P + X * (Dc * M) * Xs := by rw [h.di]; noncomm_ring
      _ = -(X * be * (-(D * dN)) * P) + X * (Dc * M) * Xs := by rw [← h.bd]; noncomm_ring
      _ = _ := by rw [← h.gk]; noncomm_ring
  have e3 : (P * dNs * Rs + X * Ms) * I0s * Ds = -(P * K * dG * (bs * Xs)) + X * (Ms * Dcs) * Xs := by
    calc (P * dNs * Rs + X * Ms) * I0s * Ds = (P * dNs * Rs + X * Ms) * (I0s * Ds) := by noncomm_ring
      _ = P * dNs * (Rs * Dcs) * Xs + X * (Ms * Dcs) * Xs := by rw [h.id]; noncomm_ring
      _ = -(P * (-(dNs * Ds)) * bs * Xs) + X * (Ms * Dcs) * Xs := by rw [← h.db]; noncomm_ring
      _ = _ := by rw [← h.kg]; noncomm_ring
  have e4 : dG = (P * K + D * a + X * be) * dG * (K * P + as * Ds + bs * Xs) := by rw [h.l1, h.r1]
  have e5 : D * a * dG * (as * Ds) = D * H * Ds + D * H * Ds := by
    calc D * a * dG * (as * Ds) = D * (a * dG * as) * Ds := by noncomm_ring
      _ = _ := by rw [← hH]; noncomm_ring
  have e6 : X * (Dc * M) * Xs + X * (Ms * Dcs) * Xs = -(X * be * dG * (bs * Xs)) := by
    calc X * (Dc * M) * Xs + X * (Ms * Dcs) * Xs = X * (Dc * M + Ms * Dcs) * Xs := by noncomm_ring
      _ = _ := by rw [hM]; noncomm_ring
  have e7 : D * a * dG = D * a * dG * (K * P) + D * a * dG * (as * Ds) + D * a * dG * (bs * Xs) := by
    calc D * a * dG = D * a * (dG * (K * P + as * Ds + bs * Xs)) := by rw [h.r1]
      _ = _ := by noncomm_ring
  have e8 : dG * (as * Ds) = P * K * dG * (as * Ds) + D * a * dG * (as * Ds) + X * be * dG * (as * Ds) := by
    calc dG * (as * Ds) = (P * K + D * a + X * be) * dG * (as * Ds) := by rw [h.l1]
      _ = _ := by noncomm_ring
  have e9 : dG = P * K * dG * (K * P) + P * K * dG * (as * Ds) + P * K * dG * (bs * Xs) + D * a * dG * (K * P) +
      D * a * dG * (as * Ds) + D * a * dG * (bs * Xs) + X * be * dG * (K * P) + X * be * dG * (as * Ds) +
      X * be * dG * (bs * Xs) := by
    refine e4.trans ?_
    noncomm_ring
  calc _ = -(D * a * dG) + D * H * Ds + D * (I0 * (R * dN * P + M * Xs)) + (-(dG * (as * Ds)) + D * H * Ds +
        (P * dNs * Rs + X * Ms) * I0s * Ds) := by noncomm_ring
    _ = -(D * a * dG) + D * a * dG * (as * Ds) - dG * (as * Ds) - X * be * dG * (K * P) - P * K * dG * (bs * Xs) +
        (X * (Dc * M) * Xs + X * (Ms * Dcs) * Xs) := by rw [e2, e3, e5]; abel
    _ = -dG := by
      rw [e6]
      linear_combination (norm := abel) e9 - e7 - e8 + e1

end JRel

end YMFlow.M3.Proofs.Generator
