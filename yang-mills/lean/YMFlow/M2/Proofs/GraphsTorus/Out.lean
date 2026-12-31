module

public import YMFlow.M2.Proofs.GraphsTorus.PerInvOps
public import YMFlow.M2.Statements.Heat
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.LatticeSym.LatticeSym02
import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Taylor.Taylor20
import YMFlow.Lib.Torus.Torus03

/-!
# GraphsTorus: the periodic coarse kernel against the kernel of `ℤ⁴` at a tuple of small diameter

For a coarse kernel `V` invariant under the coarse periods, `P_L V(π s) - V(s)` is the sum over the lifts of `π s`
other than the translate of `s`; each of them has a fine diameter at least `L_f / 2` when `2 diam s ≤ L_c`, so the
sum is at most `e^{-r L_f/2} ‖V‖_r`. `lk`, `exists_lk` are copied from the proof of x.heatops
(`YMFlow/M2/Proofs/HeatOps/Lifts.lean`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.GraphsTorus

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem dvd_of_proj_eq {L : ℕ+} {x y : Pt ℤ} (h : proj L x = proj L y) (k : Dir) : (L : ℤ) ∣ y k - x k :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub (x k) (y k) L).1 (congrFun h k)

theorem le_natAbs_add_mul (a u : ℤ) (L : ℕ) (hu : u ≠ 0) : L ≤ (a + L * u).natAbs + a.natAbs := by
  have h1 : ((L : ℤ) * u).natAbs = L * u.natAbs := by rw [Int.natAbs_mul]; rfl
  have h2 : 1 ≤ u.natAbs := Int.natAbs_pos.2 hu
  have h3 : ((L : ℤ) * u).natAbs ≤ (a + L * u).natAbs + (-a).natAbs := by
    have := Int.natAbs_add_le (a + L * u) (-a)
    rwa [show a + L * u + -a = L * u by ring] at this
  rw [Int.natAbs_neg] at h3
  have : L ≤ L * u.natAbs := Nat.le_mul_of_pos_right L h2
  omega

theorem natAbs_le_tupleDiam {d : ℕ} (es : Fin d → Link ℤ) (i i' : Fin d) (k : Dir) :
    ((es i).1 k - (es i').1 k).natAbs ≤ tupleDiam es :=
  (Lib.LatticeSym.natAbs_le_pdist _ _ k).trans
    (Finset.le_sup (f := fun st : Fin d × Fin d => ldist (es st.1) (es st.2)) (Finset.mem_univ (i, i')))

theorem natAbs_le_posDiam {b d : ℕ} (es : Fin d → Link ℤ) (i i' : Fin d) (k : Dir) :
    b * ((es i).1 k - (es i').1 k).natAbs ≤ posDiam (fun c : Link ℤ => coarseZ b c.1) es := by
  refine le_trans ?_ (Lib.LatticeSym.pdist_le_posDiam (fun c : Link ℤ => coarseZ b c.1) es i i')
  refine le_trans (le_of_eq ?_) (Lib.LatticeSym.natAbs_le_pdist _ _ k)
  simp only [coarseZ, ← mul_sub, Int.natAbs_mul, Int.natAbs_natCast]

/-- A lift of `π s` which is not the translate of `s` by the period `L_c w₀` has a fine diameter at least `L_f/2`. -/
theorem far_of_ne {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {d : ℕ} (hd : 1 ≤ d)
    (s t : Fin d → Link ℤ × LieIdx N) (hs : 2 * tupleDiam (fun i => (s i).1) ≤ (Lc : ℕ)) (w₀ : Pt ℤ)
    (hproj : ∀ k, (projLink Lc (t k).1, (t k).2) = (projLink Lc (s k).1, (s k).2))
    (h0 : (t ⟨0, hd⟩).1.1 = (s ⟨0, hd⟩).1.1 + (Lc : ℤ) • w₀)
    (hne : t ≠ fun k => (csh Lc w₀ (s k).1, (s k).2)) :
    (Lf : ℕ) ≤ 2 * posDiam (fun c : Link ℤ => coarseZ b c.1) (fun k => (t k).1) := by
  obtain ⟨i, hi⟩ : ∃ i, t i ≠ (csh Lc w₀ (s i).1, (s i).2) := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  have hp := hproj i
  simp only [projLink, Prod.mk.injEq] at hp
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
  obtain ⟨k, hk⟩ : ∃ k, (t i).1.1 k ≠ (s i).1.1 k + (Lc : ℤ) * w₀ k := by
    by_contra hc
    push Not at hc
    apply hi
    refine Prod.ext (Prod.ext ?_ hp2) hp3
    funext k
    simp only [csh, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hc k
  obtain ⟨m, hm⟩ := dvd_of_proj_eq hp1.symm k
  have hu : m - w₀ k ≠ 0 := by
    intro h
    apply hk
    have : m = w₀ k := by linarith
    rw [← this]
    linarith
  set i0 : Fin d := ⟨0, hd⟩
  have e0 : (t i0).1.1 k = (s i0).1.1 k + (Lc : ℤ) * w₀ k := by
    rw [h0]; simp
  have key : (t i).1.1 k - (t i0).1.1 k = ((s i).1.1 k - (s i0).1.1 k) + (Lc : ℤ) * (m - w₀ k) := by
    rw [e0]; linarith
  have h1 := le_natAbs_add_mul ((s i).1.1 k - (s i0).1.1 k) (m - w₀ k) Lc hu
  rw [← key] at h1
  have h2 := natAbs_le_tupleDiam (fun i => (s i).1) i i0 k
  have h3 := natAbs_le_posDiam (b := b) (fun k => (t k).1) i i0 k
  have h4 : (Lc : ℕ) ≤ 2 * ((t i).1.1 k - (t i0).1.1 k).natAbs := by omega
  rw [hL]
  calc b * (Lc : ℕ) ≤ b * (2 * ((t i).1.1 k - (t i0).1.1 k).natAbs) := Nat.mul_le_mul_left b h4
    _ = 2 * (b * ((t i).1.1 k - (t i0).1.1 k).natAbs) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 h3

/-- **The periodic coarse kernel at a tuple of small diameter**: `|P_L V(π s) - V(s)| ≤ e^{-r L_f/2} ‖V‖_r`. -/
theorem perCK_close {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {r : ℝ} (hr : 0 ≤ r) {d : ℕ} (hd : 1 ≤ d)
    (V : CKern (Link ℤ) N d) (hV : CPerInv Lc V) (s : Fin d → Link ℤ × LieIdx N)
    (hs : 2 * tupleDiam (fun i => (s i).1) ≤ (Lc : ℕ)) :
    ‖perCK Lc V (fun i => (projLink Lc (s i).1, (s i).2)) - V s‖ₑ ≤
      ENNReal.ofReal (Real.exp (-(r * (Lf : ℝ) / 2))) * kernANorm (posZ b ∘ Sum.inr) r V := by
  classical
  set i0 : Fin d := ⟨0, hd⟩
  obtain ⟨v, hv⟩ := Lib.Torus.exists_lk (L := Lc) (s i0).1
  set w₀ : Pt ℤ := -v
  let T := {s' : Fin d → Link ℤ × LieIdx N //
    (∀ k, (projLink Lc (s' k).1, (s' k).2) = (projLink Lc (s k).1, (s k).2)) ∧
    ∀ k : Fin d, (k : ℕ) = 0 → (s' k).1 = liftLink (projLink Lc (s k).1)}
  have hlift : (csh Lc w₀ (s i0).1) = liftLink (projLink Lc (s i0).1) := by
    conv_lhs => rw [hv]
    simp only [csh, Lib.Torus.lk, liftLink, w₀, smul_neg, add_neg_cancel_right]
  let sstar : T := ⟨fun k => (csh Lc w₀ (s k).1, (s k).2), fun k => by
      simp only [csh, projLink, Lib.Taylor.proj_add_smul], fun k hk => by
      have : k = i0 := Fin.ext hk
      subst this
      exact hlift⟩
  let pos : Link ℤ → Pt ℤ := posZ b ∘ Sum.inr
  by_cases htop : kernANorm pos r V = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne']
    exact le_top
  have hx : ∀ t : T, (t.1 i0).1 = liftLink (projLink Lc (s i0).1) := fun t => t.2.2 i0 rfl
  have hsum : Summable fun t : T => V t.1 := by
    refine Lib.Series.summable_of_enorm (ne_top_of_le_ne_top htop ?_)
    exact (Lib.Series.tsum_le_anch pos hr (fun u => ‖V u‖ₑ) _ i0 (fun t : T => t.1) Subtype.val_injective hx).trans
      (Lib.Series.anch_le_kernANorm pos r V _ i0)
  have hper : perCK Lc V (fun i => (projLink Lc (s i).1, (s i).2)) = ∑' t : T, V t.1 := rfl
  rw [hper, hsum.tsum_eq_add_tsum_ite sstar]
  have hVs : V sstar.1 = V s := hV w₀ s
  rw [hVs, add_sub_cancel_left]
  refine enorm_tsum_le_tsum_enorm.trans ?_
  calc ∑' t : T, ‖(if t = sstar then 0 else V t.1)‖ₑ
      ≤ ∑' t : T, ENNReal.ofReal (Real.exp (-(r * (Lf : ℝ) / 2))) *
          (ENNReal.ofReal (Real.exp (r * posDiam pos (fun k => (t.1 k).1))) * ‖V t.1‖ₑ) := by
        refine ENNReal.tsum_le_tsum fun t => ?_
        by_cases ht : t = sstar
        · simp [ht]
        rw [if_neg ht, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine le_mul_of_one_le_left zero_le ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
        have hf := far_of_ne hL hd s t.1 hs w₀ t.2.1 (by rw [hx t, ← hlift]; rfl)
          (fun h => ht (Subtype.ext h))
        have hf' : (Lf : ℝ) ≤ 2 * (posDiam pos (fun k => (t.1 k).1) : ℝ) := by exact_mod_cast hf
        nlinarith
    _ = ENNReal.ofReal (Real.exp (-(r * (Lf : ℝ) / 2))) * ∑' t : T,
          ENNReal.ofReal (Real.exp (r * posDiam pos (fun k => (t.1 k).1))) * ‖V t.1‖ₑ := ENNReal.tsum_mul_left
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        exact (Lib.Series.tsum_le_anch' pos r (fun u => ‖V u‖ₑ) _ i0 (fun t : T => t.1) Subtype.val_injective hx).trans
          (Lib.Series.anch_le_kernANorm pos r V _ i0)

end YMFlow.M2.Proofs.GraphsTorus
