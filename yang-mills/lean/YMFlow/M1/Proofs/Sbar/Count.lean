module

public import YMFlow.M1.Proofs.Sbar.Sum
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Torus.Torus08

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

theorem sdiam_imageSet_le (σ : PointSym) (Y : Finset (Link ℤ)) :
    sdiam (σ.imageSet Y) ≤ sdiam Y + 1 := by
  conv_lhs => unfold sdiam
  refine Finset.sup_le fun ee hee => ?_
  obtain ⟨e1, e2⟩ := ee
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hee
  simp only at h1 h2
  rw [Lib.LatticeSym.imageSet_eq, Finset.mem_image] at h1 h2
  obtain ⟨e, he, rfl⟩ := h1
  obtain ⟨f, hf, rfl⟩ := h2
  show ldist (Lib.LatticeSym.linkMap σ e) (Lib.LatticeSym.linkMap σ f) ≤ sdiam Y + 1
  have h1 : ldist e f ≤ sdiam Y := Lib.Torus.ldist_le_sdiam he hf
  have := Lib.LatticeSym.lk_pdist σ e f
  unfold ldist at h1 ⊢
  omega

/-- If `Y` has diameter below the side, the projection of `ℤ⁴` to the torus (followed by a translation) is
injective on `Y`. -/
theorem injOn_psi (x : Pt (Torus L)) (Y : Finset (Link ℤ)) (hY : sdiam Y < (L : ℕ)) :
    Set.InjOn (fun l : Link ℤ => (proj L l.1 + x, l.2)) (Y : Set (Link ℤ)) := by
  rintro ⟨y, i⟩ hl ⟨y', i'⟩ hl' h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  subst h2
  have : y = y' := by
    funext k
    have h3 := congrFun h1 k
    simp only [proj, Pi.add_apply, add_left_inj] at h3
    have h4 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3.symm
    have h5 : pdist y y' ≤ sdiam Y := Lib.Torus.ldist_le_sdiam hl hl'
    have h6 := Lib.LatticeSym.natAbs_le_pdist y y' k
    have h7 : (y k - y' k).natAbs < (L : ℕ) := by omega
    have h8 := Int.eq_zero_of_abs_lt_dvd h4 (by
      rw [Int.abs_eq_natAbs]; exact_mod_cast h7)
    omega
  rw [this]

/-- A sum over a family of points with a predicate which selects at most `|T|` points. -/
theorem tsum_ite_le {ι : Type} (P : ι → Prop) [DecidablePred P] (T : Finset ι)
    (hT : ∀ x, P x → x ∈ T) (a : ℝ≥0∞) :
    ∑' x, (if P x then a else 0) ≤ (T.card : ℝ≥0∞) * a := by
  rw [tsum_eq_sum (s := T)]
  · calc ∑ x ∈ T, (if P x then a else 0) ≤ ∑ _x ∈ T, a := by
          gcongr with x _
          split_ifs <;> simp
      _ = (T.card : ℝ≥0∞) * a := by simp
  · intro x hx
    have : ¬ P x := fun h => hx (hT x h)
    simp [this]

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

/-- The sum over all sets of `|X|` times the weighted norm, from the bound `E_bound`. -/
theorem sum_card_le (j : ℕ) (hj : j ≤ 6) :
    ∑ X : Finset (Link (Torus L)), (X.card : ℝ≥0∞) *
        (ENNReal.ofReal (Real.exp (c * sdiam X / Real.log α ^ 2) * d.τ ^ j) * supDeriv (d.E X) X j) ≤
      (Fintype.card (Link (Torus L)) : ℝ≥0∞) * ENNReal.ofReal (α ^ (-1 - c)) := by
  have h1 : ∀ X : Finset (Link (Torus L)), (X.card : ℝ≥0∞) *
      (ENNReal.ofReal (Real.exp (c * sdiam X / Real.log α ^ 2) * d.τ ^ j) * supDeriv (d.E X) X j) =
      ∑ f : Link (Torus L), (if f ∈ X then
        ENNReal.ofReal (Real.exp (c * sdiam X / Real.log α ^ 2) * d.τ ^ j) * supDeriv (d.E X) X j
        else 0) := by
    intro X
    rw [← Finset.sum_filter, show Finset.univ.filter (fun f => f ∈ X) = X by ext f; simp,
      Finset.sum_const, nsmul_eq_mul]
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ f : Link (Torus L), ∑ X : Finset (Link (Torus L)), (if f ∈ X then
        ENNReal.ofReal (Real.exp (c * sdiam X / Real.log α ^ 2) * d.τ ^ j) * supDeriv (d.E X) X j
        else 0)
      ≤ ∑ _f : Link (Torus L), ENNReal.ofReal (α ^ (-1 - c)) := by
        gcongr with f _
        rw [← Finset.sum_filter]
        exact d.E_bound f j hj
    _ = _ := by simp

end

end YMFlow.M1.Sbar
