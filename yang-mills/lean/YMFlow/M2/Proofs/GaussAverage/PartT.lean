module

public import YMFlow.M2.Proofs.GaussAverage.PartZ
public import YMFlow.M2.Proofs.GaussAverage.TorusPt
public import YMFlow.M2.Proofs.GaussAverage.TorusSum
import YMFlow.Lib.Torus.Torus10

/-!
# l.gaussaverage on the torus (09:23-28)

A field of the torus is a periodic field of `ℤ⁴` and a derivative of `𝓡` of the torus is the sum over the
lifts of the links (x.remainder, periodisation): the bounds of `ℤ⁴` summed over the lifts, with the
torus distances at most the distances of the lifts and the coordinates of `multivariateGaussian 0 Sg` of
variance `Sg((e,a),(e,a)) ≤ D`.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem tupleDiam_cons_proj_le {L : ℕ+} {j : ℕ} (e : Link ℤ) (es : Fin j → Link (Torus L))
    (fs : (i : Fin j) → {f : Link ℤ // projLink L f = es i}) :
    tupleDiam (Fin.cons (projLink L e) es : Fin (j + 1) → Link (Torus L)) ≤
      tupleDiam (Fin.cons e (fun i => (fs i).1) : Fin (j + 1) → Link ℤ) := by
  have h : (Fin.cons (projLink L e) es : Fin (j + 1) → Link (Torus L)) =
      fun k => projLink L ((Fin.cons e (fun i => (fs i).1) : Fin (j + 1) → Link ℤ) k) := by
    funext k
    refine Fin.cases rfl (fun i => ?_) k
    simp only [Fin.cons_succ]
    exact (fs i).2.symm
  rw [h]
  exact tupleDiam_proj_le _

theorem diag_le {L : ℕ+} {Sg : Matrix (Link (Torus L) × LieIdx N) (Link (Torus L) × LieIdx N) ℝ}
    (hS : Sg.PosSemidef) {D : ℝ} (hd : ∀ e, ∑ a, Sg (e, a) (e, a) ≤ D) (e : Link (Torus L))
    (a : LieIdx N) : Sg (e, a) (e, a) ≤ D :=
  (Finset.single_le_sum (f := fun a => Sg (e, a) (e, a)) (fun _ _ => hS.diag_nonneg)
    (Finset.mem_univ a)).trans (hd e)

/-- **l.gaussaverage on the torus.** -/
theorem partT (hR : Remainder.Stmt N ε K) : GaussAverage.PartT N ε K := by
  intro c Cj q u CW CR D hD ε₁ hε₁
  obtain ⟨c₀, C₀, hc₀, hC₀, hev⟩ := hR.2.2.2.2.2.2.1 q c Cj
  have hPer := hR.2.2.2.2.2.2.2
  have hT := hR.1
  obtain ⟨k, hk⟩ := exists_threshold 1
  refine ⟨Cfin N c₀ C₀ u ε₁ D D (max (CR (D + k) (ε₁ / 2)) 0), ?_⟩
  intro W hW F m hm A hA Sg hS hd
  have hβ : 3 ≤ F.βs m := (F.adm m hm).three_le
  have hev' := hev F m hm (W F m hm)
  have hu : 0 ≤ u := hW.2.2.2.1
  have hsm := (hPer q c Cj F m hm (W F m hm) A).1
  refine ⟨fun x k es Xs => (hsm k _ es Xs).contDiffAt.of_le (by norm_num), fun j hj es => ?_,
    fun j hj e₁ => ?_⟩
  · have hj' : j + 1 ≤ 3 := by simp at hj; omega
    exact ((torus_meas hT hPer F m hm (W F m hm) hj' es).comp
      (measurable_const.add (Lib.Torus.measurable_fieldOfCoord _))).aemeasurable
  · have hj' : j < 3 := by simpa using hj
    have hl : 0 ≤ Real.log (F.βs m) := Real.log_nonneg (by linarith)
    obtain ⟨e, he⟩ : ∃ e : Link ℤ, projLink (F.side m) e = e₁ := ⟨_, projLink_liftPt e₁⟩
    subst he
    rw [← tsum_fintype (L := SummationFilter.unconditional _)]
    exact torus_rows hc₀ hC₀.le hu hε₁ (by linarith) (by linarith) (le_max_right _ _) hβ hev'
      (rem_dep hT q F m hm (W F m hm)) (by omega) e (by positivity)
      (by have := hk _ hβ D hD; linarith)
      (good_rem hW (by have := Nat.cast_nonneg (α := ℝ) k; linarith) hε₁ F m hm hj' e)
      (multivariateGaussian 0 Sg) (periodic (F.side m) A) (fun f => hA _)
      (fun x => periodic (F.side m) (fieldOfCoord x))
      (torus_tail hS (by linarith) (diag_le hS hd)) (F.side m) _
      (fun es x => torus_cdm_le hPer F m hm (W F m hm) (A + fieldOfCoord x) (by omega) e es) _
      (fun es fs => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
        (by have := (Nat.cast_le (α := ℝ)).2 (tupleDiam_cons_proj_le e es fs); linarith) (by linarith)))

end YMFlow.M2.Proofs.GaussAverage
