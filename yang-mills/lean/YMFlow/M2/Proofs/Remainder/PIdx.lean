module

public import YMFlow.M2.Proofs.Remainder.PReindex
public import YMFlow.M2.Proofs.Remainder.PE
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.PJ3
import YMFlow.Lib.Torus.Torus08

/-!
# The terms of `𝓡_m` over a fundamental domain of the translations by `Lℤ⁴`

The index of `𝓡_m` (`Flow.RemIdx`) is `PDom × ℤ⁴`: a term of the fundamental domain `PDom` (points of
the torus, lifted by `liftPt`) and a translation `L z`. For the W-blocks the translation acts on the base
point; for the E-block, read through the point symmetry `σ`, on the anchor shift `y` by `L σ⁻¹ z`. In each
case the term at the index `(k, z)` is the term `k` composed with `θ_{Lz}` (`remTerm_pBij`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem translate_add {G : Type} (a b : Pt ℤ) (V : Field ℤ G) :
    translate (a + b) V = translate a (translate b V) := by
  funext f
  simp only [translate, add_assoc]

theorem translate_comp_phiL' {L : ℕ+} (w : Pt ℤ) (V : Field ℤ (SU N)) (e₀ : Link (Torus L))
    (y : Pt ℤ) : (translate w V) ∘ Lib.Misc.phiL e₀ y = V ∘ Lib.Misc.phiL e₀ (y + w) := by
  funext e
  simp only [Function.comp_apply, translate, Lib.Misc.phiL, add_assoc]

theorem ap_zsmul (σ : PointSym) (a : ℤ) (z : Pt ℤ) : Lib.LatticeSym.ap σ (a • z) = a • Lib.LatticeSym.ap σ z := by
  funext k
  simp only [Lib.LatticeSym.ap_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- `ap σ⁻¹` on `ℤ⁴`. -/
def apZ (σ : PointSym) : Pt ℤ ≃ Pt ℤ where
  toFun := Lib.LatticeSym.ap (inversePointSym σ)
  invFun := Lib.LatticeSym.ap σ
  left_inv x := by rw [← Lib.LatticeSym.ap_mul, Lib.LatticeSym.inv_mulPS, Lib.LatticeSym.ap_id]
  right_inv x := by rw [← Lib.LatticeSym.ap_mul, Lib.LatticeSym.mulPS_inv, Lib.LatticeSym.ap_id]

theorem ap_apZ (σ : PointSym) (z : Pt ℤ) : Lib.LatticeSym.ap σ (apZ σ z) = z := (apZ σ).left_inv z

/-- The W-blocks: `((x, Y), z) ↦ (liftPt x + L z, Y)`. -/
def wEquiv (L : ℕ+) : (Pt (Torus L) × Finset (Link ℤ)) × Pt ℤ ≃ Pt ℤ × Finset (Link ℤ) where
  toFun p := (ptEquiv L (p.1.1, p.2), p.1.2)
  invFun t := ((((ptEquiv L).symm t.1).1, t.2), ((ptEquiv L).symm t.1).2)
  left_inv p := by simp
  right_inv t := by simp

/-- The E-block: `((σ, X, e₀, x), z) ↦ (σ, X, e₀, liftPt x + L σ⁻¹ z)`. -/
def eEquiv {S : Type} (L : ℕ+) :
    ((PointSym × S) × (Link (Torus L) × Pt (Torus L))) × Pt ℤ ≃
      (PointSym × S) × (Link (Torus L) × Pt ℤ) where
  toFun p := (p.1.1, (p.1.2.1, ptEquiv L (p.1.2.2, apZ p.1.1.1 p.2)))
  invFun t := ((t.1, (t.2.1, ((ptEquiv L).symm t.2.2).1)),
    (apZ t.1.1).symm ((ptEquiv L).symm t.2.2).2)
  left_inv p := by simp
  right_inv t := by simp

variable (F : Flow K) (m : ℕ) (q : ℕ)

/-- The fundamental domain. -/
abbrev PDom : Type :=
  (Pt (Torus (F.side m)) × Finset (Link ℤ)) ⊕
    (EDom F m ⊕ (Fin (q + 1) × (Pt (Torus (F.side m)) × Finset (Link ℤ))))

/-- The fundamental domain inside the index of `𝓡_m`. -/
def pIota : PDom F m q → F.RemIdx m q
  | Sum.inl t => Sum.inl (liftPt t.1, t.2)
  | Sum.inr (Sum.inl k) => Sum.inr (Sum.inl (k.1, (k.2.1, liftPt k.2.2)))
  | Sum.inr (Sum.inr (h, t)) => Sum.inr (Sum.inr (h, (liftPt t.1, t.2)))

/-- The index of `𝓡_m` as `PDom × ℤ⁴`. -/
def pBij : PDom F m q × Pt ℤ ≃ F.RemIdx m q :=
  (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr (wEquiv _)
    ((Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr (eEquiv _)
      ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (wEquiv _))))))

/-- **The term at `(k, z)` is the term `k` composed with `θ_{Lz}`.** -/
theorem remTerm_pBij (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (W : Fin (q + 1) → LocalAction N c' Cj')
    (k : PDom F m q) (z : Pt ℤ) (B : Field ℤ (Lie N)) :
    F.remTerm m hm q W (pBij F m q (k, z)) B =
      F.remTerm m hm q W (pIota F m q k) (translate (((F.side m : ℕ+) : ℤ) • z) B) := by
  rcases k with t | k | ⟨h, t⟩
  · show F.βs m * F.Wterm m hm t.2 (translate (liftPt t.1 + ((F.side m : ℕ+) : ℤ) • z) _) = _
    rw [translate_add]
    rfl
  · show F.remTerm m hm q W (Sum.inr (Sum.inl (k.1, (k.2.1,
      liftPt k.2.2 + ((F.side m : ℕ+) : ℤ) • apZ k.1.1 z)))) B =
      F.remTerm m hm q W (Sum.inr (Sum.inl (k.1, (k.2.1, liftPt k.2.2))))
        (translate (((F.side m : ℕ+) : ℤ) • z) B)
    rw [Lib.Misc.remTerm_inl_inr, Lib.Misc.remTerm_inl_inr]
    unfold Lib.Misc.eG Lib.Misc.Gfun
    refine congrArg₂ (· * ·) rfl (congrArg _ ?_)
    set V := expField (F.βs m ^ (-(1 : ℝ) / 2) • B)
    have hV : expField (F.βs m ^ (-(1 : ℝ) / 2) • translate (((F.side m : ℕ+) : ℤ) • z) B) =
        translate (Lib.LatticeSym.ap k.1.1 (((F.side m : ℕ+) : ℤ) • apZ k.1.1 z)) V := by
      rw [ap_zsmul, ap_apZ]
      rfl
    rw [hV, Lib.Torus.translate_pull, translate_comp_phiL']
  · show -(F.βs m ^ ((1 : ℝ) - h) * (W h).a t.2
      (translate (liftPt t.1 + ((F.side m : ℕ+) : ℤ) • z) _)) = _
    rw [translate_add]
    rfl

end YMFlow.M2.Proofs.Remainder
