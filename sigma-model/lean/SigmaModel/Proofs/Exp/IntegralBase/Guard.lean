module

public import SigmaModel.Proofs.Exp.IntegralBase.FactorJets

/-! A smooth localiser in the short graph domain of SelectionIntegralBase, L1485–L1491. -/

public section

namespace SigmaModel.IntegralBase

open Filter Set
open scoped Matrix

variable {G : Type} [AddCommGroup G] {n : ℕ}

@[expose] noncomputable def graphGuard (T : Periods G) (E : Finset (EdgeOf G))
    (a b : ℝ) (V : Config G n) : ℝ :=
  ∏ e ∈ E, radialCutoff a b (T.diff V e)

theorem guard_one_germ (T : Periods G) (E : Finset (EdgeOf G)) {a b : ℝ}
    (hab : a < b) (V : Config G n) (hV : ∀ e ∈ E, ‖T.diff V e‖ ^ 2 < a)
    {j : ℕ} (A : Fin j → G → Skew n) :
    (fun z => graphGuard T E a b (rotateSpins A z V)) =ᶠ[nhds 0] fun _ => 1 := by
  obtain ⟨_,_,hc⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_,_,hone,_,_⟩ := hc a b hab
  have hcont (x : G) : Continuous (fun z => (rotateSpins A z V x : Amb n)) := by
    rw [show (fun z => (rotateSpins A z V x : Amb n)) =
      ObsJets.rotated 1 (V x) (ObsJets.parameterGenerator (fun i => A i x) 1) from by
        funext z
        simp [ObsJets.rotateSpins_ambient,ObsJets.rotated,ObsJets.parameterGenerator_apply]]
    exact (ObsJets.rotated_smooth (r := (⊤ : ℕ∞)) _ _ _).continuous
  have h : ∀ᶠ z in nhds 0, ∀ e ∈ E, ‖T.diff (rotateSpins A z V) e‖ ^ 2 < a := by
    apply (eventually_all_finset E).mpr
    intro e he
    have hc' : Continuous (fun z => ‖T.diff (rotateSpins A z V) e‖ ^ 2) :=
      ((hcont _).sub (hcont _)).norm.pow 2
    apply hc'.continuousAt.eventually_lt continuousAt_const
    simpa only [rotate_zero] using hV e he
  filter_upwards [h] with z hz
  exact Finset.prod_eq_one fun e he => hone _ (hz e he).le

theorem guard_zero_germ (T : Periods G) (E : Finset (EdgeOf G)) {a b : ℝ}
    (hab : a < b) (V : Config G n) (e : EdgeOf G) (he : e ∈ E)
    (hV : b < ‖T.diff V e‖ ^ 2) {j : ℕ} (A : Fin j → G → Skew n) :
    (fun z => graphGuard T E a b (rotateSpins A z V)) =ᶠ[nhds 0] fun _ => 0 := by
  obtain ⟨_,_,hc⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_,_,_,hzero,_⟩ := hc a b hab
  have hcont (x : G) : Continuous (fun z => (rotateSpins A z V x : Amb n)) := by
    rw [show (fun z => (rotateSpins A z V x : Amb n)) =
      ObsJets.rotated 1 (V x) (ObsJets.parameterGenerator (fun i => A i x) 1) from by
        funext z
        simp [ObsJets.rotateSpins_ambient,ObsJets.rotated,ObsJets.parameterGenerator_apply]]
    exact (ObsJets.rotated_smooth (r := (⊤ : ℕ∞)) _ _ _).continuous
  have hc' : Continuous (fun z => ‖T.diff (rotateSpins A z V) e‖ ^ 2) :=
    ((hcont _).sub (hcont _)).norm.pow 2
  have h : ∀ᶠ z in nhds 0, b < ‖T.diff (rotateSpins A z V) e‖ ^ 2 := by
    apply continuousAt_const.eventually_lt hc'.continuousAt
    simpa only [rotate_zero] using hV
  filter_upwards [h] with z hz
  exact Finset.prod_eq_zero he (hzero _ hz.le)

theorem guard_bound (T : Periods G) (E : Finset (EdgeOf G)) {a b : ℝ}
    (hab : a < b) (hb : 0 < b) (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (V : Config G n) j (A : Fin j → G → Skew n),
      ContDiffAt ℝ r (fun z => graphGuard T E a b (rotateSpins A z V)) 0 ∧
      ((∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        2 * ‖v‖) →
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun z => graphGuard T E a b (rotateSpins A z V)) 0‖ ≤
        (C * (j + 1) * E.card) ^ k) := by
  obtain ⟨C,hC,hF,h01,_,hFb⟩ := radial_cutoff_bounds n r hab hb
  refine ⟨4 * (r.factorial : ℝ) * C, by
    have hf : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
    nlinarith,?_⟩
  intro V j A
  let f := fun e z => radialCutoff a b (T.diff (rotateSpins A z V) e)
  have hs (x : G) : ContDiff ℝ (⊤ : ℕ∞) (fun z => (rotateSpins A z V x : Amb n)) := by
    rw [show (fun z => (rotateSpins A z V x : Amb n)) =
      ObsJets.rotated 1 (V x) (ObsJets.parameterGenerator (fun i => A i x) 1) from by
        funext z
        simp [ObsJets.rotateSpins_ambient,ObsJets.rotated,ObsJets.parameterGenerator_apply]]
    exact ObsJets.rotated_smooth _ _ _
  have hf (e : EdgeOf G) : ContDiff ℝ (⊤ : ℕ∞) (f e) :=
    hF.comp ((hs _).sub (hs _))
  refine ⟨contDiffAt_prod fun e _ => ((hf e).of_le (by simp)).contDiffAt,fun hA k hk => ?_⟩
  have hder (x : G) (i : ℕ) (hi : 1 ≤ i) :
      ‖iteratedFDeriv ℝ i (fun z => (rotateSpins A z V x : Amb n)) 0‖ ≤
          (2 * (j + 1 : ℝ)) ^ i := by
    have h := (scaled_displacement A V x (u := 1) (by norm_num) le_rfl
      (fun i v => by simpa using hA i x v)).2 i
    simpa only [inv_one,one_smul,show (fun z => (rotateSpins A z V x : Amb n) - V x) =
        (fun z => (rotateSpins A z V x : Amb n)) - fun _ => (V x : Amb n) from rfl,
      iteratedFDeriv_sub_apply ((hs x).of_le (by simp : (i : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
        contDiffAt_const,iteratedFDeriv_const_of_ne (by omega : i ≠ 0),Pi.zero_apply,sub_zero]
      using h
  have hdiff (e : EdgeOf G) (i : ℕ) (hi : 1 ≤ i) :
      ‖iteratedFDeriv ℝ i (fun z => T.diff (rotateSpins A z V) e) 0‖ ≤ (4*(j+1:ℝ))^i := by
    change ‖iteratedFDeriv ℝ i ((fun z => (rotateSpins A z V (T.tip e) : Amb n)) -
      fun z => (rotateSpins A z V e.1 : Amb n)) 0‖ ≤ _
    rw [iteratedFDeriv_sub_apply ((hs _).of_le (by simp : (i : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
      ((hs _).of_le (by simp : (i : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt]
    refine (norm_sub_le _ _).trans (add_le_add (hder _ i hi) (hder _ i hi) |>.trans ?_)
    have h2 : (2 : ℝ) ≤ 2 ^ i := le_self_pow₀ (by norm_num) (by omega)
    calc
      _ = 2 * (2*(j+1:ℝ))^i := by ring
      _ ≤ 2^i * (2*(j+1:ℝ))^i := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by rw [← mul_pow]; congr 1; ring
  have hfb (e : EdgeOf G) (i : ℕ) (hi : i ≤ r) :
      ‖iteratedFDeriv ℝ i (f e) 0‖ ≤ (4 * (r.factorial : ℝ) * C * (j+1))^i := by
    by_cases hz : i = 0
    · subst i
      rw [norm_iteratedFDeriv_zero,pow_zero,Real.norm_of_nonneg (h01 _).1]
      exact (h01 _).2
    · have H := norm_iteratedFDeriv_comp_le hF ((hs _).sub (hs _)) (by simp)
        (0 : Fin j → ℝ) (C := C) (D := 4 * (j+1))
        (fun l hl => hFb l (hl.trans hi) _) (fun l hl _ => hdiff e l hl)
      have hf' : (i.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hi
      have hC' : (1 : ℝ) ≤ (r.factorial : ℝ) * C :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos r) hC
      refine H.trans ?_
      calc
        _ ≤ ((r.factorial : ℝ)*C) * (4*(j+1))^i := by gcongr
        _ ≤ (((r.factorial : ℝ)*C) * (4*(j+1)))^i := by
          rw [mul_pow (((r.factorial : ℝ)*C))]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC' hz)
            (show 0 ≤ (4*(j+1:ℝ))^i by positivity)
        _ = _ := by congr 1; ring
  have hj := product_deriv_bound (f := f) (a := fun _ => 1)
    (c := fun _ => 4 * (r.factorial : ℝ) * C * (j+1)) (r := r) (x := 0) E
    (fun _ _ => zero_le_one) (fun _ _ => by positivity)
    (fun e _ => ((hf e).of_le (by simp)).contDiffAt)
    (fun e _ i hi => by simpa only [one_mul] using hfb e i hi)
  simpa [graphGuard,f,Finset.sum_const,nsmul_eq_mul,mul_comm (E.card : ℝ)] using hj.2 k hk

end SigmaModel.IntegralBase



