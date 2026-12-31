module

public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Scales
public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Cells
public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Transfer
public import SigmaModel.Proofs.Cost.Budget.SeriesTools

/-! FieldShortRefinement, L8114–L8129. The level telescope and the
parent-weight subtraction with the radial error. -/

public section

namespace SigmaModel.FieldShortRefinementAux

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The fine end of the refinement telescope is bounded by a convergent
geometric sum, with one power of the selected stiffness. -/
theorem split_tail {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R : ℕ} [NeZero R] {β r B p C V : ℝ}
      {S : ℕ → ℝ} {i k : ℕ} {f : E2 → ℝ},
      0 < r → 2 ≤ p → 0 < C → 0 ≤ V → i ≤ k → 1 ≤ S k →
      (∀ j ≤ k, IsRemaining n β ((L : ℝ) ^ j) (S j)) →
      (∀ j, 1 ≤ j → j ≤ i →
        eLpNorm (fun q => fieldLevelAverage L β r B S (j - 1) f q -
          fieldLevelAverage L β r B S j f q)
          (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (C * (S (j - 1) / S k) ^ (((n : ℝ) - 2)⁻¹ / 2)) *
          ENNReal.ofReal ((L : ℝ)^j / r * V)) →
      eLpNorm (fun q => fieldLevelAverage L β r B S 0 f q -
        fieldLevelAverage L β r B S i f q) (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (K * C * S i * ((L : ℝ)^i / r) * V) := by
  have hγ := SpinPredictionBounds.gamma_pos hn hL
  let a (v : ℕ) := (1 / 2 : ℝ)^v * (1 + 2 * stiffGamma n L * (v + 1))
  have ha : Summable a := by
    have h := CostBudget.summable_geometric_affine_rpow
      (ρ := 1/2) (c := 1 + 2 * stiffGamma n L) (a := 1)
      (by norm_num) (by norm_num) (by positivity) (by norm_num)
    refine h.of_nonneg_of_le (fun v => by dsimp [a]; positivity) fun v => ?_
    simp only [a, Real.rpow_one]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) v]
  let K := 1 + ∑' v, a v
  have ha₀ : 0 ≤ ∑' v, a v := tsum_nonneg fun v => by dsimp [a]; positivity
  have hK : 0 < K := by dsimp [K]; linarith
  refine ⟨K, hK, ?_⟩
  intro R _ β r B p C V S i k f hr hp hC hV hik hSk hS hsplit
  let μ := torusLaw β R R n
  let F (j : ℕ) := fieldLevelAverage (n := n) (t := R) (w := R) L β r B S j f
  have hSi : 1 ≤ S i := hSk.trans
    (SpinPredictionBounds.remaining_anti hn hL (hS i hik) (hS k le_rfl) hik)
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : ((n : ℝ) - 2)⁻¹ / 2 ≤ 1 := by
    linarith [inv_le_one_of_one_le₀ (show 1 ≤ (n : ℝ) - 2 by linarith)]
  let b (v : ℕ) := ENNReal.ofReal (C * S i * ((L : ℝ)^i / r) * V * a v)
  have hb (v : ℕ) (hv : v < i) :
      eLpNorm (F (i - (v + 1)) - F (i - v)) (ENNReal.ofReal p) μ ≤ b v := by
    have ht := hsplit (i-v) (by omega) (by omega)
    rw [show i - v - 1 = i - (v + 1) by omega] at ht
    refine ht.trans ?_
    let j := i - (v + 1)
    have hj : j ≤ i := by dsimp [j]; omega
    have hanti := SpinPredictionBounds.remaining_anti hn hL (hS j (hj.trans hik))
      (hS k le_rfl) (hj.trans hik)
    have hratio : 1 ≤ S j / S k := (one_le_div (by linarith)).mpr hanti
    have hspace := (SpinPredictionBounds.remaining_spacing hn hL (hS j (hj.trans hik))
      (hS i hik) hj hSi).2
    rw [show i - j = v + 1 by dsimp [j]; omega, Nat.cast_add, Nat.cast_one] at hspace
    have hbound : (S j / S k) ^ (((n : ℝ) - 2)⁻¹ / 2) ≤
        S i * (1 + 2 * stiffGamma n L * (v + 1)) := by
      calc
        _ ≤ (S j / S k) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hratio hexp
        _ ≤ S j := by rw [Real.rpow_one]; exact div_le_self (by linarith) hSk
        _ ≤ _ := by
          have hnon : 0 ≤ 2 * stiffGamma n L * ((v : ℝ) + 1) := by positivity
          nlinarith [mul_nonneg (sub_nonneg.mpr hSi) hnon]
    have hw : (L : ℝ) ^ (i-v) / r ≤ ((L : ℝ)^i / r) * (1/2 : ℝ)^v := by
      have he : (L : ℝ)^i = (L : ℝ)^(i-v) * (L : ℝ)^v := by
        nth_rw 1 [show i = i-v+v by omega]
        rw [pow_add]
      rw [he]
      have hpow : 1 ≤ (L : ℝ)^v * (1/2 : ℝ)^v := by
        rw [← mul_pow]
        exact one_le_pow₀ (by linarith)
      calc
        _ ≤ ((L : ℝ)^(i-v) / r) * ((L : ℝ)^v * (1/2 : ℝ)^v) :=
          le_mul_of_one_le_right (by positivity) hpow
        _ = _ := by ring
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [b, a]
    calc
      _ ≤ C * (S i * (1 + 2 * stiffGamma n L * (v + 1))) *
          (((L : ℝ)^i / r) * (1/2 : ℝ)^v * V) := by
        gcongr
      _ = _ := by ring
  have ht (l : ℕ) (hl : l ≤ i) :
      eLpNorm (F (i - l) - F i) (ENNReal.ofReal p) μ ≤ ∑ v ∈ Finset.range l, b v := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ]
      have he : F (i - (l+1)) - F i =
          (F (i-l) - F i) + (F (i-(l+1)) - F (i-l)) := by abel
      rw [he]
      exact (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr (by linarith : 1 ≤ p))).trans
        (add_le_add (ih (by omega)) (hb l (by omega)))
  have hh := ht i le_rfl
  rw [Nat.sub_self] at hh
  refine hh.trans ?_
  unfold b
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (C * S i * ((L : ℝ)^i / r) * V) * K := by
      gcongr
      exact (ha.sum_le_tsum _ fun _ _ => by dsimp [a]; positivity).trans (by dsimp [K]; linarith)
    _ = _ := by ring

private def childLabels {d : ℕ} (hd : 0 < d) :
    Lattice × (Fin 2 → Fin d) ≃ Lattice :=
  Equiv.ofBijective (fun p => Bg.Cell.childIndex p.1 p.2) ⟨Bg.Cell.childIndex_injective hd, by
    intro z
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    let a : Lattice := fun i => z i / (d : ℤ)
    let u : Fin 2 → Fin d := fun i => ⟨(z i % (d : ℤ)).toNat, by
      have h₁ := Int.emod_nonneg (z i) hd'.ne'
      have h₂ := Int.emod_lt_of_pos (z i) hd'
      omega⟩
    refine ⟨(a,u), ?_⟩
    funext i
    have hm := Int.emod_nonneg (z i) hd'.ne'
    simp only [Bg.Cell.childIndex, a, u, Int.ofNat_toNat, max_eq_left hm]
    exact Int.mul_ediv_add_emod (z i) (d : ℤ)⟩

private theorem corner_child {R s d : ℕ} (z : Lattice) (u : Fin 2 → Fin d) :
    fieldCorner R R s (Bg.Cell.childIndex z u) =
      fieldCorner R R (s*d) z +
        (((s * (u 0).val : ℕ) : ZMod R), ((s * (u 1).val : ℕ) : ZMod R)) := by
  simp only [fieldCorner, Bg.reduceSite, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Bg.Cell.childIndex, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Prod.mk_add_mk]
  apply Prod.ext <;> ring

/-- Reindex the weighted sum by parents and offsets. -/
theorem grouped_error {R s d n : ℕ} [NeZero R] {ℓ A V : ℝ}
    {f : E2 → ℝ} (hf : IsFieldBV f A V) (hℓ : 0 < ℓ) (hd : 0 < d)
    (F : Config (MobOffset s) n → Amb n) (q : Config (Site R R) n) :
    (∑' z : Lattice, fieldWeight (ℓ / d) f z •
      F (mobCellSpins (fieldCorner R R s z) q)) =
    ∑' z : Lattice, ∑ u : Fin 2 → Fin d,
      fieldWeight (ℓ / d) f (fun i => (d : ℤ) * z i + (u i : ℕ)) •
      F (mobCellSpins (fieldCorner R R s (fun i => (d : ℤ) * z i + (u i : ℕ))) q) := by
  let w := fieldWeight (ℓ / d) f
  let g (z : Lattice) := w z • F (mobCellSpins (fieldCorner R R s z) q)
  have hw : (Function.support w).Finite :=
    Bg.Cell.cellMass_finite_support hf.2.2.2.2.1 0 (by positivity)
  have hg : Summable g :=
    summable_of_hasFiniteSupport (hw.subset fun z hz => by
      intro h
      apply hz
      change w z • F (mobCellSpins (fieldCorner R R s z) q) = 0
      rw [show w z = 0 from h, zero_smul])
  let e := childLabels hd
  have hpair : Summable (fun p : Lattice × (Fin 2 → Fin d) => g (e p)) :=
    e.summable_iff.mpr hg
  change (∑' z, g z) = _
  rw [← e.tsum_eq g, hpair.tsum_prod]
  exact tsum_congr fun _ => tsum_fintype _

/-- Averages on a parent indexed by its planar children are the literal
offset average to which the radial comparison applies. -/
theorem parent_average_eq {R s d n : ℕ} (F : Config (MobOffset s) n → Amb n)
    (z : Lattice) (q : Config (Site R R) n) :
    ((d : ℝ)^2)⁻¹ • ∑ u : Fin 2 → Fin d,
      F (mobCellSpins (fieldCorner R R s (fun i => (d : ℤ) * z i + (u i : ℕ))) q) =
      mobAverage (fieldCorner R R (s*d) z) s d (fun a => F (mobCellSpins a q)) := by
  unfold mobAverage
  congr 1
  let e := finTwoArrowEquiv (Fin d)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro u _
  rw [show (fun i => (d : ℤ) * z i + (u i : ℕ)) = Bg.Cell.childIndex z u from rfl,
    corner_child]
  rfl

end
end SigmaModel.FieldShortRefinementAux
