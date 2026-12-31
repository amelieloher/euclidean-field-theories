module

public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Tactic.LinearCombination

/-!
# l.generator, helper: the algebra of the joint space

In a ring: from the relations of `Q'`, `Π`, `𝒢∘`, `Ĩ`, `Ĩ₀` (x.joint) the decomposition `1 = P̂𝒦 + 𝒟a + Ξβ` of the joint
fields, `a𝒟 = 1 - Ĩ₀ℛ`, `𝒟Ĩ₀ = Ξ𝒟_c`, `Ξ*𝒦 = 𝒦_cβ`, `𝒦𝒟 = 0`.
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Generator

variable {A : Type*} [Ring A]

/-- The relations of the gapped objects of the joint construction. `f`, `g`, `p`, `q`: the identities of the fine and
the coarse links, the fine and the coarse points; `iF`, `iC` the embeddings of the links, `E` the projection onto the
internal functions. -/
structure GRel (f g p q iF iC iFs iCs KQ Kf Q Qs Df Dfs Dc R Rs S Go I It I0 : A) : Prop where
  ff : iFs * iF = f
  cc : iCs * iC = g
  fc : iFs * iC = 0
  cf : iCs * iF = 0
  iFf : iF * f = iF
  fKQ : f * KQ = KQ
  KQf : KQ * f = KQ
  fQs : f * Qs = Qs
  fDf : f * Df = Df
  Dff : Dfs * f = Dfs
  fIt : f * It = It
  fI : f * I = I
  gDc : g * Dc = Dc
  Qf : Q * f = Q
  Dcq : Dc * q = Dc
  Dfp : Df * p = Df
  pp : p * p = p
  pI0 : p * I0 = I0
  Rp : R * p = R
  RRs : R * Rs = q
  qR : q * R = R
  RS : R * S = 0
  SRs : S * Rs = 0
  pS : p * S = S
  Sp : S * p = S
  SL : S * ((p - Rs * R) * Dfs * (Df * (p - Rs * R))) = p - Rs * R
  kq : KQ = Kf + Qs * Q
  kfd : Kf * Df = 0
  qd : Q * Df = Dc * R
  PiGo : (f - Df * (p - Rs * R) * (S * ((p - Rs * R) * Dfs))) * Go = Go
  GoPi : Go * (f - Df * (p - Rs * R) * (S * ((p - Rs * R) * Dfs))) = Go
  GoK : Go * ((f - Df * (p - Rs * R) * (S * ((p - Rs * R) * Dfs))) * (KQ *
    (f - Df * (p - Rs * R) * (S * ((p - Rs * R) * Dfs))))) = f - Df * (p - Rs * R) * (S * ((p - Rs * R) * Dfs))
  it : It = Go * Qs + (f - (f - Df * (p - Rs * R) * (S * ((p - Rs * R) * Dfs)))) * I
  ri : R * I0 = q
  di : Df * I0 = It * Dc

namespace GRel

variable {f g p q iF iC iFs iCs KQ Kf Q Qs Df Dfs Dc R Rs S Go I It I0 : A}

/-- `1 - Rs R` is absorbed by `S`. -/
theorem ES (h : GRel f g p q iF iC iFs iCs KQ Kf Q Qs Df Dfs Dc R Rs S Go I It I0) : (p - Rs * R) * S = S := by
  rw [sub_mul, mul_assoc, h.RS, mul_zero, sub_zero, h.pS]

theorem RE (h : GRel f g p q iF iC iFs iCs KQ Kf Q Qs Df Dfs Dc R Rs S Go I It I0) : R * (p - Rs * R) = 0 := by
  rw [mul_sub, ← mul_assoc, h.RRs, h.Rp, h.qR, sub_self]

/-- The main identities of `Dp = S fD*`, `fD = Df E`, `Π = f - fD Dp`. -/
theorem main (h : GRel f g p q iF iC iFs iCs KQ Kf Q Qs Df Dfs Dc R Rs S Go I It I0) {E Dp Pi : A}
    (hE : E = p - Rs * R) (hDp : Dp = S * (E * Dfs)) (hPi : Pi = f - Df * E * Dp) :
    Dp * (Df * E) = E ∧ E * Dp = Dp ∧ R * Dp = 0 ∧ Df * Dp = f - Pi ∧ Go * KQ = Pi ∧ Go * Qs = Pi * It ∧
      Dp * I = Dp * It := by
  have hES : E * S = S := by rw [hE]; exact h.ES
  have hRE : R * E = 0 := by rw [hE]; exact h.RE
  have a1 : Dp * (Df * E) = E := by
    have := h.SL
    rw [← hE] at this
    rw [hDp]
    simpa only [mul_assoc] using this
  have a2 : E * Dp = Dp := by rw [hDp, ← mul_assoc, hES]
  have a3 : R * Dp = 0 := by rw [hDp, ← mul_assoc, h.RS, zero_mul]
  have a4 : Df * Dp = f - Pi := by rw [hPi, mul_assoc, a2]; abel
  have b1 : Go * Pi = Go := by have := h.GoPi; rwa [← hE, ← hDp, ← hPi] at this
  have b2 : Pi * Go = Go := by have := h.PiGo; rwa [← hE, ← hDp, ← hPi] at this
  have b3 : Go * (Pi * (KQ * Pi)) = Pi := by have := h.GoK; rwa [← hE, ← hDp, ← hPi] at this
  have b4 : It = Go * Qs + (f - Pi) * I := by have := h.it; rwa [← hE, ← hDp, ← hPi] at this
  have c1 : KQ * (Df * E) = 0 := by
    calc KQ * (Df * E) = Kf * Df * E + Qs * (Q * Df) * E := by rw [h.kq]; noncomm_ring
      _ = Qs * Dc * (R * E) := by rw [h.kfd, h.qd]; noncomm_ring
      _ = 0 := by rw [hRE, mul_zero]
  have c2 : Go * KQ = Pi := by
    calc Go * KQ = Go * (KQ * f) := by rw [h.KQf]
      _ = Go * (KQ * Pi) + Go * (KQ * (Df * E)) * Dp := by rw [hPi]; noncomm_ring
      _ = Go * Pi * (KQ * Pi) := by rw [c1, b1]; noncomm_ring
      _ = Pi := by rw [mul_assoc, b3]
  have d1 : Dp * Df * Dp = Dp := by
    calc Dp * Df * Dp = Dp * (Df * E) * Dp := by rw [mul_assoc, mul_assoc, mul_assoc, a2]
      _ = Dp := by rw [a1, a2]
  have d2 : Pi * (f - Pi) = 0 := by
    have e1 : Pi = f - Df * Dp := by rw [a4]; abel
    calc Pi * (f - Pi) = (f - Df * Dp) * (Df * Dp) := by rw [a4]; nth_rewrite 1 [e1]; rw [a4]
      _ = f * Df * Dp - Df * (Dp * Df * Dp) := by noncomm_ring
      _ = 0 := by rw [h.fDf, d1]; noncomm_ring
  refine ⟨a1, a2, a3, a4, c2, ?_, ?_⟩
  · calc Go * Qs = Pi * Go * Qs + Pi * (f - Pi) * I := by rw [b2, d2]; noncomm_ring
      _ = Pi * (Go * Qs + (f - Pi) * I) := by noncomm_ring
      _ = Pi * It := by rw [← b4]
  · have e0 : Dp * f = Dp := by rw [hDp, mul_assoc, mul_assoc, h.Dff]
    have e2 : Dp * Pi = 0 := by
      calc Dp * Pi = Dp * f - Dp * (Df * E) * Dp := by rw [hPi]; noncomm_ring
        _ = 0 := by rw [e0, a1, a2, sub_self]
    have e1 : Dp * Go = 0 := by rw [← b2, ← mul_assoc, e2, zero_mul]
    calc Dp * I = Dp * Go * Qs + (Dp * f - Dp * Pi) * I := by rw [e0, e1, e2]; noncomm_ring
      _ = Dp * (Go * Qs + (f - Pi) * I) := by noncomm_ring
      _ = Dp * It := by rw [← b4]

/-- **`1 = P̂𝒦 + 𝒟a + Ξβ`** on the joint fields. -/
theorem one (h : GRel f g p q iF iC iFs iCs KQ Kf Q Qs Df Dfs Dc R Rs S Go I It I0) {Dp : A}
    (hDp : Dp = S * ((p - Rs * R) * Dfs)) :
    iF * Go * iFs * (iF * KQ * iFs - iF * Qs * iCs - iC * Q * iFs + iC * iCs) +
      (iF * Df + iC * (Dc * R)) * (Dp * iFs - Dp * I * iCs) + (iF * It + iC) * iCs = iF * iFs + iC * iCs := by
  obtain ⟨-, -, a3, a4, g1, g2, g5⟩ := h.main rfl hDp rfl
  set Pi := f - Df * (p - Rs * R) * Dp with hPi
  calc _ = iF * Go * (iFs * iF) * KQ * iFs - iF * Go * (iFs * iF) * Qs * iCs - iF * Go * (iFs * iC) * Q * iFs +
        iF * Go * (iFs * iC) * iCs + iF * (Df * Dp) * iFs - iF * Df * (Dp * I) * iCs + iC * Dc * (R * Dp) * iFs -
        iC * Dc * (R * Dp) * I * iCs + iF * It * iCs + iC * iCs := by noncomm_ring
    _ = iF * Go * (f * KQ) * iFs - iF * Go * (f * Qs) * iCs + iF * (f - Pi) * iFs - iF * (Df * Dp) * It * iCs +
        iF * It * iCs + iC * iCs := by rw [h.ff, h.fc, a3, a4, g5, ← a4]; noncomm_ring
    _ = iF * (Go * KQ) * iFs - iF * (Go * Qs) * iCs + iF * (f - Pi) * iFs - iF * (f * It - Pi * It) * iCs +
        iF * It * iCs + iC * iCs := by rw [h.fKQ, h.fQs, a4]; noncomm_ring
    _ = iF * f * iFs + iC * iCs := by rw [g1, g2, h.fIt]; noncomm_ring
    _ = _ := by rw [h.iFf]

/-- `𝒦𝒟 = 0` on the joint space. -/
theorem kd (h : GRel f g p q iF iC iFs iCs KQ Kf Q Qs Df Dfs Dc R Rs S Go I It I0) :
    (iF * KQ * iFs - iF * Qs * iCs - iC * Q * iFs + iC * iCs) * (iF * Df + iC * (Dc * R)) = 0 := by
  have e1 : KQ * Df = Qs * (Dc * R) := by rw [h.kq, add_mul, h.kfd, zero_add, mul_assoc, h.qd]
  calc _ = iF * (KQ * (iFs * iF)) * Df + iF * KQ * (iFs * iC) * (Dc * R) - iF * Qs * (iCs * iF) * Df -
        iF * Qs * ((iCs * iC) * Dc) * R - iC * (Q * (iFs * iF)) * Df - iC * Q * (iFs * iC) * (Dc * R) +
        iC * (iCs * iF) * Df + iC * ((iCs * iC) * Dc) * R := by noncomm_ring
    _ = iF * (KQ * Df) - iF * Qs * Dc * R - iC * (Q * Df) + iC * Dc * R := by
      rw [h.ff, h.fc, h.cf, h.cc, h.gDc, h.KQf, h.Qf]; noncomm_ring
    _ = 0 := by rw [e1, h.qd]; noncomm_ring

/-- `𝒟Ĩ₀ = Ξ𝒟_c` on the joint space. -/
theorem dI (h : GRel f g p q iF iC iFs iCs KQ Kf Q Qs Df Dfs Dc R Rs S Go I It I0) :
    (iF * Df + iC * (Dc * R)) * I0 = (iF * It + iC) * Dc := by
  calc _ = iF * (Df * I0) + iC * (Dc * (R * I0)) := by noncomm_ring
    _ = _ := by rw [h.di, h.ri, h.Dcq]; noncomm_ring

/-- `β𝒟 = 𝒟_cℛ`. -/
theorem bd (h : GRel f g p q iF iC iFs iCs KQ Kf Q Qs Df Dfs Dc R Rs S Go I It I0) :
    iCs * (iF * Df + iC * (Dc * R)) = Dc * R := by
  calc _ = iCs * iF * Df + (iCs * iC * Dc) * R := by noncomm_ring
    _ = _ := by rw [h.cf, h.cc, h.gDc]; noncomm_ring

/-- `a𝒟 = 1 - Ĩ₀ℛ`. -/
theorem aD (h : GRel f g p q iF iC iFs iCs KQ Kf Q Qs Df Dfs Dc R Rs S Go I It I0) {Dp : A}
    (hDp : Dp = S * ((p - Rs * R) * Dfs)) :
    (Dp * iFs - Dp * I * iCs) * (iF * Df + iC * (Dc * R)) = p - I0 * R := by
  obtain ⟨a1, -, -, -, -, -, g5⟩ := h.main rfl hDp rfl
  have e1 : R * (p - I0 * R) = 0 := by rw [mul_sub, h.Rp, ← mul_assoc, h.ri, h.qR, sub_self]
  have e2 : (p - Rs * R) * (p - I0 * R) = p - I0 * R := by
    calc _ = p * p - (p * I0) * R - Rs * (R * (p - I0 * R)) := by noncomm_ring
      _ = _ := by rw [e1, h.pp, h.pI0]; noncomm_ring
  calc _ = Dp * ((iFs * iF) * Df) + Dp * (iFs * iC) * (Dc * R) - Dp * I * (iCs * iF) * Df -
        Dp * I * ((iCs * iC) * Dc) * R := by noncomm_ring
    _ = Dp * Df - Dp * I * Dc * R := by rw [h.ff, h.fc, h.cf, h.cc, h.gDc, h.fDf]; noncomm_ring
    _ = Dp * (Df * p) - Dp * (It * Dc) * R := by rw [g5, h.Dfp]; noncomm_ring
    _ = Dp * (Df * (p - I0 * R)) := by rw [← h.di]; noncomm_ring
    _ = Dp * (Df * (p - Rs * R)) * (p - I0 * R) := by rw [mul_assoc, mul_assoc, e2]
    _ = _ := by rw [a1, e2]

/-- `Ξ*𝒦 = 𝒦_cβ` from the two clauses of x.joint. -/
theorem xk (h : GRel f g p q iF iC iFs iCs KQ Kf Q Qs Df Dfs Dc R Rs S Go I It I0) {Dp K D Xs Kc a : A}
    (hDp : Dp = S * ((p - Rs * R) * Dfs)) (h1 : Xs * (K * (iF * It + iC)) = Kc)
    (h2 : Xs * (K * (iF * (f - Df * (p - Rs * R) * Dp))) = 0) (hKD : K * D = 0) (hK : K * (iF * iFs + iC * iCs) = K)
    (h3 : iF * Go * iFs * K + D * a + (iF * It + iC) * iCs = iF * iFs + iC * iCs) : Xs * K = Kc * iCs := by
  have b2 : (f - Df * (p - Rs * R) * Dp) * Go = Go := by rw [hDp]; exact h.PiGo
  calc Xs * K = Xs * (K * (iF * iFs + iC * iCs)) := by rw [hK]
    _ = Xs * (K * (iF * Go)) * iFs * K + Xs * (K * D) * a + Xs * (K * (iF * It + iC)) * iCs := by
      rw [← h3]; noncomm_ring
    _ = Xs * (K * (iF * ((f - Df * (p - Rs * R) * Dp) * Go))) * iFs * K + Kc * iCs := by rw [hKD, h1, b2]; noncomm_ring
    _ = Xs * (K * (iF * (f - Df * (p - Rs * R) * Dp))) * Go * iFs * K + Kc * iCs := by noncomm_ring
    _ = _ := by rw [h2]; noncomm_ring

end GRel

end YMFlow.M3.Proofs.Generator
