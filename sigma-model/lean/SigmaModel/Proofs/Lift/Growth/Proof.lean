module

public import SigmaModel.Statements.Lift.ErrorLocal
public import SigmaModel.Proofs.Lift.Growth.Action
public import SigmaModel.Proofs.Lift.Growth.Trace
public import SigmaModel.Proofs.Lift.Growth.Support
public import SigmaModel.Proofs.Lift.Gaussian.Covariance

/-! LiftErrorGrowth, L3995, L4064 and L4096–L4104.
The reverse action contributes one differentiated density factor, and the supported
columns cost polynomially many terms at every order. -/

public section

namespace SigmaModel

open Classical Bg LiftGrowth

private theorem sum_entry_le (f : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k) (m k : ℕ) (hk : k < m) :
    f k ≤ ∑ j ∈ Finset.range m, f j :=
  Finset.single_le_sum (fun j _ => hf j) (Finset.mem_range.mpr hk)

private theorem nat_sum_entry_le (f : ℕ → ℕ) (m k : ℕ) (hk : k < m) :
    f k ≤ ∑ j ∈ Finset.range m, f j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)

private theorem scale_bound {b K P : ℝ} (hb : 1 ≤ b) (hK : 0 ≤ K)
    (hKP : K ≤ P) {e E : ℕ} (he : e ≤ E) :
    K * b ^ e ≤ P * b ^ E := by
  exact mul_le_mul hKP (pow_le_pow_right₀ hb he) (by positivity) (hK.trans hKP)

private theorem power_growth (r : ℕ) {P : ℝ} (hP : 1 ≤ P) :
    let H := P * 2 ^ r * P + 1
    H ^ r * (H * P + P * P) ≤ (2 ^ r + 1) ^ r * (2 ^ r + 2) * P ^ (2 * r + 3) := by
  dsimp only
  let H := P * 2 ^ r * P + 1
  have hp : 0 ≤ P := by linarith
  have hH : 0 ≤ H := by positivity
  have hH' : H ≤ (2 ^ r + 1) * P ^ 2 := by
    have hp₂ : 1 ≤ P ^ 2 := one_le_pow₀ hP
    dsimp [H]
    nlinarith
  have hz : H * P + P * P ≤ (2 ^ r + 2) * P ^ 3 := by
    have hp₃ : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP (by omega)
    calc
      _ ≤ ((2 ^ r + 1) * P ^ 2) * P + P ^ 3 := by
        rw [pow_two] at hp₃
        gcongr
      _ = _ := by ring
  calc
    _ ≤ ((2 ^ r + 1) * P ^ 2) ^ r * ((2 ^ r + 2) * P ^ 3) :=
      mul_le_mul (pow_le_pow_left₀ hH hH' _) hz (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring

private theorem grow_aux (hSmooth : LiftOneSmooth.Stmt) (hRange : LiftOneRange.Stmt) :
    LiftErrorGrowth.Stmt := by
  classical
  intro n hn L instL hL φ A F σpoly Bpoly d c C Q hc hcC hQ r
  have hQ0 : 0 ≤ Q := by linarith
  have ha (k : ℕ) := LocActionDerivative.proof n hn A Q hQ (k + 1) (by omega)
  choose KA hKA hact using ha
  have hb (k : ℕ) := LocBlockDerivative.proof n hn A (k + 1) (by omega)
  choose EB KB hKB hblock using hb
  choose EU hsmooth using hSmooth n hn L hL φ A F σpoly Bpoly d c C Q hc hcC hQ
  obtain ⟨N, hN, hcount⟩ := columnSupport_card n
  let m := r + 2
  let E := 36 + (r + 1) + ∑ k ∈ Finset.range m, (EB k + EU k)
  refine ⟨E * (2 * r + 3), ?_⟩
  intro J Cjet
  choose KU bU hKU hbU hker using fun k => hsmooth k J Cjet
  obtain ⟨bR, hbR, hrange⟩ := hRange n hn L hL φ A F σpoly Bpoly d Cjet J
  let KA' := Q ^ (r + 1) * ∑ k ∈ Finset.range m, KA k
  let KB' := ∑ k ∈ Finset.range m, KB k
  let KU' := ∑ k ∈ Finset.range m, KU k
  let K := 1 + N + 3 * (KA' + KB') + KU'
  let b₀ := bR + ∑ k ∈ Finset.range m, bU k
  have hKA' : 0 ≤ KA' := by
    dsimp [KA']
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => (hKA k).le)
  have hKB' : 0 ≤ KB' := Finset.sum_nonneg fun k _ => (hKB k).le
  have hKU' : 0 ≤ KU' := Finset.sum_nonneg fun k _ => (hKU k).le
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hKpos : 0 < K := by linarith
  have hbU' k : 0 ≤ bU k := (Real.exp_pos 1).le.trans (hbU k).le
  have hb₀ : Real.exp 1 < b₀ := by
    exact hbR.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hbU' k))
  refine ⟨(2 ^ r + 1) ^ r * (2 ^ r + 2) * K ^ (2 * r + 3), b₀, by positivity, hb₀, ?_⟩
  intro R β b κ Cfree Jh X hg hcomp hβ hstrength hratio i hi D hmatch hlocal hJ hC
    hspec hbi hperiod a w hw q V
  obtain ⟨hDR, hDi, hDb, hDnext, _, _⟩ := hmatch
  have hgrid : D.grid = R.grid i := by rw [LiftStepData.grid, hDR, hDi]
  have hreg (j : ℕ) : (R.grid j).IsRegular A := by
    rw [hg]
    have h := hlocal.2.1
    rwa [hgrid, hg] at h
  have hb : 1 ≤ b i := hstrength i hi.le
  let P := K * b i ^ E
  have hP : 1 ≤ P := by
    exact one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hb)
  have heU k (hk : k < m) : EU k ≤ E := by
    have h := nat_sum_entry_le (fun k => EB k + EU k) m k hk
    dsimp [E]
    omega
  have heB k (hk : k < m) : EB k ≤ E := by
    have h := nat_sum_entry_le (fun k => EB k + EU k) m k hk
    dsimp [E]
    omega
  have hN' : N * b i ^ 36 ≤ P := scale_bound hb hN.le (by dsimp [K]; linarith)
    (by dsimp [E]; omega)
  have hDsmall (k : ℕ) (hk : k < m) : bU k ≤ D.strength := by
    rw [hDb]
    exact (sum_entry_le bU hbU' m k hk).trans
      ((le_add_of_nonneg_left ((Real.exp_pos 1).le.trans hbR.le)).trans hbi)
  have hkbound (k : ℕ) (hk : k < m) :=
    hker k D (hDsmall k hk) hJ hlocal hC hspec (by rw [hDb, hDnext]; exact (hratio i hi).1)
      (by rw [hDb, hDnext]; exact (hratio i hi).2) X i hperiod
  have hUS := (hkbound 0 (by dsimp [m]; omega)).1
  let S := columnSupport (n := n) X D.grid i (Real.log (b i))
  have hpos (V : Config ((liftAux L D.strength).Grp 1) n) :
      (liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)).PosDef := by
    rw [hC]
    exact (LiftGaussian.proof c C hc hcC _ _ (hspec V)).1
  have hS (x a) (hx : x ∉ S a) (q V) : D.kernel X i q V x a = 0 := by
    have fr := (hrange D (by rw [hDb]; exact
      (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hbU' k)).trans hbi)
      hJ hlocal hpos X i hperiod x a).1
    apply fr _ _ _
    rw [hDb]
    exact lt_of_not_ge (fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hcard (a : LiftLabel (X.Grp (i + 1)) n) : (S a).card ≤ P :=
    (hcount X D.grid i hperiod.1 (b i) hb a).trans hN'
  have hjet (x a) (z : LocWord (X.Grp i ⊕ X.Grp (i + 1)) n)
      (hz : z.length ≤ r + 1) (hunit : z.IsUnit)
      (p : Config (X.Grp i ⊕ X.Grp (i + 1)) n) :
      |locWordDeriv z (fun v => D.kernel X i (v ∘ Sum.inl) (v ∘ Sum.inr) x a) p| ≤ P := by
    have hk : z.length < m := by dsimp [m]; omega
    have h := (hkbound z.length hk).2 z rfl hunit x a p
    rw [hDb] at h
    apply h.trans (scale_bound hb (hKU z.length).le _ (heU z.length hk))
    have hku := sum_entry_le KU (fun k => (hKU k).le) m z.length hk
    dsimp [K]
    linarith
  let B := (KA' + KB') * b i ^ E
  have hB : 0 ≤ B := by positivity
  have hact' (j : ℕ) (hj : j = i ∨ j = i + 1) (z : LocWord (X.Grp j) n)
      (hl : 1 ≤ z.length) (hm : z.length ≤ r + 1) (hu : z.IsUnit) (p : Config (X.Grp j) n) :
      |locWordDeriv z (X.locAction R.grid b β j) p| ≤ B := by
    have hjh : j ≤ Jh := by rcases hj with rfl | rfl <;> omega
    let k := z.length - 1
    have hk : k < m := by dsimp [k, m]; omega
    have hz : z.length = k + 1 := by dsimp [k]; omega
    have hh := (hact k R.grid X b β Jh hcomp hβ hstrength
      (fun j hj => ⟨hreg j, (hratio j hj).1⟩) j hjh z hz hu).2 p
    have hKK := sum_entry_le KA (fun j => (hKA j).le) m k hk
    have hqj : b j ≤ Q * b i := by
      rcases hj with rfl | rfl
      · exact le_mul_of_one_le_left (by positivity) hQ
      · exact (hratio i hi).2
    have hKa : 0 ≤ KA k := (hKA k).le
    have hbj : 0 ≤ b j := zero_le_one.trans (hstrength j hjh)
    refine hh.2.trans ?_
    calc
      _ ≤ KA k * (Q * b i) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbj hqj _) hKa
      _ = (KA k * Q ^ (k + 1)) * b i ^ (k + 1) := by rw [mul_pow]; ring
      _ ≤ B := by
        apply scale_bound hb (mul_nonneg hKa (pow_nonneg hQ0 _)) _ (by dsimp [E, k]; omega)
        have hqpow : Q ^ (k + 1) ≤ Q ^ (r + 1) := pow_le_pow_right₀ hQ (by omega)
        dsimp [B, KA']
        nlinarith only [mul_le_mul hqpow hKK (hKA k).le (by positivity :
          0 ≤ Q ^ (r + 1)), hKB']
  have hblock' (z : LocWord ((R.grid i).block ⊕ Unit) n)
      (hl : 1 ≤ z.length) (hm : z.length ≤ r + 1) (hu : z.IsUnit)
      (p : Config ((R.grid i).block ⊕ Unit) n) :
      |locWordDeriv z (fun p => blockLog (R.grid i) (b i) (ambientConfig p)) p| ≤ B := by
    let k := z.length - 1
    have hk : k < m := by dsimp [k, m]; omega
    have hz : z.length = k + 1 := by dsimp [k]; omega
    have h := hblock k (R.grid i) (b i) (hreg i) hb z hz hu p
    apply h.trans (scale_bound hb (hKB k).le _ (heB k hk))
    have hkb := sum_entry_le KB (fun k => (hKB k).le) m k hk
    linarith
  obtain ⟨Dact, hDact, heDact, hDactBound⟩ := reverseAction_extension hn X R.grid b β
    A i (r + 1) (fun k hk => ⟨hreg k, by linarith [hstrength k (by omega)]⟩)
    (hcomp i hi) hB hact' hblock'
  have hDact' (z : LocWord (X.Grp i ⊕ X.Grp (i + 1)) n) (hl : 1 ≤ z.length)
      (hm : z.length ≤ r + 1) (hu : z.IsUnit) (p : Config (X.Grp i ⊕ X.Grp (i + 1)) n) :
      |rotWord z Dact (ambientConfig p)| ≤ P := by
    refine (hDactBound z hl hm hu p).trans ?_
    dsimp [B, P]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity)
  have heDact' (q V) :
      Dact (ambientConfig (Sum.elim q V)) = X.liftReverseAction R.grid b β i q V := by
    simpa using heDact (Sum.elim q V)
  have hbound := supported_error_bound (D.kernel X i) hUS S hS r (by positivity : 0 ≤ P)
    hcard hjet Dact hDact _ heDact' hDact' a w hw q V
  change |liftAlongWord (D.kernel X i) w
    (liftJointDiv (X.liftReverseAction R.grid b β i) (D.kernel X i) (Pi.single a 1))
      q V| ≤ _
  refine hbound.trans ((power_growth r hP).trans_eq ?_)
  dsimp [P]
  rw [mul_pow, ← pow_mul]
  ring

/-- Polynomial growth of all fixed orders of differentiated conditional lift defects. -/
theorem LiftErrorGrowth.proof_of (hSmooth : LiftOneSmooth.Stmt) (hRange : LiftOneRange.Stmt) :
    LiftErrorGrowth.Stmt :=
  grow_aux hSmooth hRange

end SigmaModel
