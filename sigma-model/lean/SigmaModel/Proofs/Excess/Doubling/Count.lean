module

public import SigmaModel.Proofs.Excess.Doubling.Step
public import SigmaModel.Proofs.Excess.Doubling.Iteration
public import SigmaModel.Proofs.Excess.Small.ExcessBound
public import SigmaModel.Proofs.Excess.RealTime.RealTime

/-! CountDoubling.Stmt, L7269–L7277. -/

public section

open Filter
open scoped Topology

namespace SigmaModel

namespace CountDoublingTools

private theorem family_realTime (hreal : CountRealTime.Stmt)
    {n : ℕ} (hn : 3 ≤ n) {β p : ℝ} (D : CountFamily n) (hβ : 0 < β)
    (hp : IsPressure n β p) (w : ℕ) [NeZero w] (hw : 3 ≤ w) :
    (∀ t : ℝ, 2 ≤ t → 0 ≤ D.s β t w ∧ 0 ≤ D.g (fun _ => p) β t w) ∧
      AntitoneOn (fun t => D.s β t w) (Set.Ici 2) ∧
      ∀ t : ℕ, ∀ [NeZero t], 3 ≤ t → D.g (fun _ => p) β t w = excess n β p t w := by
  obtain ⟨_, hpos, hanti, _, _, _, heq⟩ := hreal n hn β p hβ hp w hw (D β hβ w hw)
  simp only [CountFamily.s, CountFamily.g, CountFamily.eval, dite_eq_left hβ, dite_eq_left hw]
  exact ⟨fun t ht => (hpos t ht).2, hanti, heq⟩

private theorem dyadic_pressure (hreal : CountRealTime.Stmt)
    {n : ℕ} (hn : 3 ≤ n) {β p : ℝ} (D : CountFamily n) (hβ : 0 < β)
    (hp : IsPressure n β p) (a : ℕ) (ha : 3 ≤ a) :
    Tendsto (fun i : ℕ => D.g (fun _ => p) β (2 ^ i * a : ℕ) (2 ^ i * a) / (4 : ℝ) ^ i)
      atTop (𝓝 0) := by
  let u : ℕ → ℕ := fun i => 2 ^ i * a
  have hua (i : ℕ) : a ≤ u i := by
    dsimp [u]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hu (i : ℕ) : 3 ≤ u i := ha.trans (hua i)
  have ht : Tendsto u atTop atTop := by
    apply tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right (2 ^ i) (by omega : 0 < a))
    exact tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
  have ht' : Tendsto (fun i => u i - 3) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [ht.eventually_ge_atTop (k + 3)] with i hi
    omega
  have hprod : Tendsto (fun i => (u i - 3, u i - 3)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact ht'.prodMk ht'
  have hlim := hp.comp hprod
  have hlim' := (hlim.sub (tendsto_const_nhds (x := p))).const_mul ((a : ℝ) ^ 2)
  rw [sub_self, mul_zero] at hlim'
  apply hlim'.congr'
  filter_upwards [] with i
  have hi : NeZero (u i) := ⟨by have := hu i; omega⟩
  have he := (family_realTime hreal hn D hβ hp (u i) (hu i)).2.2 (u i) (hu i)
  change (a : ℝ) ^ 2 *
    (Real.log (partitionFn β (u i - 3 + 3) (u i - 3 + 3) n) /
      (((u i - 3 + 3 : ℕ) : ℝ) * ((u i - 3 + 3 : ℕ) : ℝ)) - p) =
    D.g (fun _ => p) β (u i) (u i) / (4 : ℝ) ^ i
  simp only [Nat.sub_add_cancel (hu i), he, excess]
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hcast : (u i : ℝ) = (2 : ℝ) ^ i * a := by simp [u]
  rw [hcast, show (4 : ℝ) ^ i = ((2 : ℝ) ^ i) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  field_simp

private theorem dyadic_step {n : ℕ} (hn : 3 ≤ n) {β p : ℝ}
    (D : CountFamily n) (hβ : 0 < β) (hp : IsPressure n β p)
    (hm : CountMesh (D.g (fun _ => p) β)) (b : ℕ) (hb : 8 ≤ b)
    (he : Even b) (hj : D.ratio β ((b : ℝ) / 2) b ≤ 1 / 100) :
    ∀ i : ℕ, let a := 2 ^ i * b
      D.ratio β ((a : ℝ) / 2) a ≤ 1 / 100 ∧
      D.ratio β ((a : ℝ) / 2) a ≤ Real.exp (-(Real.log 2 * (2 : ℝ) ^ i)) / 36 ∧
      D.ratio β ((a : ℝ) / 2) a ≤ D.ratio β ((b : ℝ) / 2) b := by
  let a : ℕ → ℕ := fun i => 2 ^ i * b
  let J : ℕ → ℝ := fun i => D.ratio β ((a i : ℝ) / 2) (a i)
  have ha (i : ℕ) : 8 ≤ a i :=
    hb.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hae (i : ℕ) : Even (a i) := he.mul_left _
  have h0 (i : ℕ) : 0 ≤ J i := by
    have h : (8 : ℝ) ≤ a i := by exact_mod_cast ha i
    exact (ratio_bounds D hβ (show 2 ≤ (a i : ℝ) / 2 by linarith) _ (by have := ha i; omega)).1
  have hs (i : ℕ) (hi : J i ≤ 1 / 100) : J (i + 1) ≤ 36 * J i ^ 2 := by
    have h := (CountDoublingStep.proof n hn β p D hβ hp hm (a i) (ha i) (hae i) hi).2.1
    have ha' : a (i + 1) = 2 * a i := by simp [a, pow_succ]; ring
    simpa only [J, ha', Nat.cast_mul, Nat.cast_ofNat,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      using h
  have hj0 : J 0 ≤ 1 / 100 := by simpa [J, a] using hj
  have hd := quadratic_decay J h0 hj0 hs
  have hmono (i : ℕ) : J i ≤ J 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h := hs i (hd i).1
      have hmul := mul_nonneg (h0 i) (show 0 ≤ 1 - 36 * J i by linarith [(hd i).1])
      exact (show J (i + 1) ≤ J i by nlinarith only [h, hmul]).trans ih
  intro i
  exact ⟨(hd i).1, (hd i).2, (hmono i).trans_eq (by simp [J, a])⟩

private theorem square_bound (hreal : CountRealTime.Stmt)
    {n : ℕ} (hn : 3 ≤ n) {β p : ℝ} (D : CountFamily n) (hβ : 0 < β)
    (hp : IsPressure n β p) (hm : CountMesh (D.g (fun _ => p) β))
    (a : ℕ) (ha : 8 ≤ a) (he : Even a) (hj : D.ratio β ((a : ℝ) / 2) a ≤ 1 / 100) :
    D.g (fun _ => p) β a a ≤ 16 * D.ratio β ((a : ℝ) / 2) a ^ 2 := by
  let G : ℕ → ℝ := fun i => D.g (fun _ => p) β (2 ^ i * a : ℕ) (2 ^ i * a)
  have hlim := dyadic_pressure hreal hn D hβ hp a (by omega)
  have hstep (i : ℕ) : 4 * G i - G (i + 1) ≤ 3 * (16 * D.ratio β ((a : ℝ) / 2) a ^ 2) := by
    let b := 2 ^ i * a
    have hb : 8 ≤ b := ha.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hbe : Even b := he.mul_left _
    have hd := dyadic_step hn D hβ hp hm a ha he hj i
    change D.ratio β ((b : ℝ) / 2) b ≤ 1 / 100 ∧ _ ∧
      D.ratio β ((b : ℝ) / 2) b ≤ D.ratio β ((a : ℝ) / 2) a at hd
    have hs := (CountDoublingStep.proof n hn β p D hβ hp hm b hb hbe hd.1).2.2
    have hJ := (ratio_bounds D hβ (show 2 ≤ (b : ℝ) / 2 by
      have : (8 : ℝ) ≤ b := by exact_mod_cast hb
      linarith) b (by omega)).1
    have hsq := pow_le_pow_left₀ hJ hd.2.2 2
    have hb' : 2 ^ (i + 1) * a = 2 * b := by dsimp [b]; ring_nf
    change 4 * D.g (fun _ => p) β b b -
      D.g (fun _ => p) β (2 ^ (i + 1) * a : ℕ) (2 ^ (i + 1) * a) ≤ _
    rw [hb']
    push_cast at hs ⊢
    nlinarith only [hs, hsq, sq_nonneg (D.ratio β ((a : ℝ) / 2) a)]
  simpa [G] using telescope_bound G (by positivity) hstep hlim

end CountDoublingTools

open CountDoublingTools

theorem CountDoubling.proof : CountDoubling.Stmt := by
  have hreal := CountRealTime.proof
  refine ⟨1, Real.log 2 / 2, by norm_num, by positivity, ?_⟩
  intro n hn β p D hβ hp hm b hb he hj w _ hw
  dsimp only
  obtain ⟨i, hi, hi'⟩ := exists_dyadic_window b w (by omega) hw
  let a := 2 ^ i * b
  have ha : 8 ≤ a := hb.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hae : Even a := he.mul_left _
  have hd := dyadic_step hn D hβ hp hm b hb he hj i
  change D.ratio β ((a : ℝ) / 2) a ≤ 1 / 100 ∧
    D.ratio β ((a : ℝ) / 2) a ≤ Real.exp (-(Real.log 2 * (2 : ℝ) ^ i)) / 36 ∧ _ at hd
  have ha8 : (8 : ℝ) ≤ a := by exact_mod_cast ha
  have hwide := (CountDoublingStep.proof n hn β p D hβ hp hm a ha hae hd.1).1 w hi hi'
  have hJ := (ratio_bounds D hβ (show 2 ≤ (a : ℝ) / 2 by linarith) a (by omega)).1
  have hw3 : 3 ≤ w := by omega
  have hrealw := family_realTime hreal hn D hβ hp w hw3
  have hce : (a : ℝ) / 2 ≤ (((w + 1) / 2 : ℕ) : ℝ) := by
    have : a ≤ 2 * ((w + 1) / 2) := by omega
    have : (a : ℝ) ≤ 2 * (((w + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hc2 : (2 : ℝ) ≤ ((w + 1) / 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ (w + 1) / 2)
  have hs := hrealw.2.1 (Set.mem_Ici.2 (show 2 ≤ (a : ℝ) / 2 by linarith))
    (Set.mem_Ici.2 hc2) hce
  have hexp := Real.abs_exp_sub_one_le (show |3 * D.ratio β ((a : ℝ) / 2) a| ≤ 1 by
    rw [abs_of_nonneg (by positivity)]
    linarith [hd.1])
  rw [abs_of_nonneg (by positivity : 0 ≤ 3 * D.ratio β ((a : ℝ) / 2) a)] at hexp
  have hs' : D.s β (((w + 1) / 2 : ℕ) : ℝ) w ≤ 6 * D.ratio β ((a : ℝ) / 2) a := by
    linarith only [hs, hwide.2.2, (abs_le.mp hexp).2]
  have hw0 := (hrealw.1 w (by exact_mod_cast (by omega : 2 ≤ w))).2
  have hg := (CountExcessBound.proof _ hm a (by omega) w w
    (by exact_mod_cast hi) hi hw0).2
  have ha0 : 0 ≤ D.g (fun _ => p) β a a := by
    let : NeZero a := ⟨by omega⟩
    exact ((family_realTime hreal hn D hβ hp a (by omega)).1 a (by linarith)).2
  have hwle : (w : ℝ) ≤ 2 * a := by exact_mod_cast hi'
  have hfac : (w : ℝ) * w / (a : ℝ) ^ 2 ≤ 4 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg w) hwle 2]
  have hga := square_bound hreal hn D hβ hp hm a ha hae hd.1
  have hg' : D.g (fun _ => p) β w w ≤ 64 * D.ratio β ((a : ℝ) / 2) a ^ 2 := by
    linarith only [hg.trans (mul_le_mul_of_nonneg_right hfac ha0), hga]
  have heq := hrealw.2.2 w hw3
  rw [← heq]
  refine ⟨add_nonneg hw0 (hrealw.1 _ hc2).1, ?_⟩
  have hsum : D.g (fun _ => p) β w w + D.s β (((w + 1) / 2 : ℕ) : ℝ) w ≤
      36 * D.ratio β ((a : ℝ) / 2) a := by
    nlinarith only [hg', hs', mul_nonneg hJ (sub_nonneg.mpr hd.1)]
  have hrate : -(Real.log 2 * (2 : ℝ) ^ i) ≤ -(Real.log 2 / 2 * w / b) := by
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have haeq : (a : ℝ) = (2 : ℝ) ^ i * b := by simp [a]
    rw [haeq] at hwle
    have hw' : (w : ℝ) / b ≤ 2 * (2 : ℝ) ^ i := by
      apply (div_le_iff₀ hb0).2
      linarith
    calc
      _ ≤ -(Real.log 2 / 2 * ((w : ℝ) / b)) := by
        have := mul_le_mul_of_nonneg_left hw'
          (show 0 ≤ Real.log 2 / 2 by positivity)
        linarith only [this, show Real.log 2 / 2 * (2 * (2 : ℝ) ^ i) =
          Real.log 2 * (2 : ℝ) ^ i by ring]
      _ = _ := by ring
  calc
    _ ≤ 36 * D.ratio β ((a : ℝ) / 2) a := hsum
    _ ≤ Real.exp (-(Real.log 2 * (2 : ℝ) ^ i)) := by linarith [hd.2.1]
    _ ≤ _ := by simpa using Real.exp_le_exp.mpr hrate

end SigmaModel
