module

public import YMFlow.M3.Proofs.Insert.Nj

/-!
# l.insert, helper: the clauses for `𝒩^χ`

`FN_R(j) = FN₁, FN₂` (`0` at `j = 0` and for `R < 2`); constants from the scaled families and the weights of
`dom`, independent of `X`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Insert

open YMFlow YMFlow.M3 YMFlow.LocalTerms

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The function `FN`. -/
def FNf (W : LocalTerms N c Cj) (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) (j : Fin 3) (i'' : Dir) (α β : LieIdx N)
    (z : Dir → ℝ) : ℝ :=
  if 2 ≤ R then (if (j : ℕ) = 1 then FN1 W X χ R i'' α β z else if (j : ℕ) = 2 then FN2 W X χ R i'' α β z else 0)
  else 0

theorem N_coef0 (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ}
    (hR : 2 ≤ R) (x : Pt ℤ) (e'' : Link ℤ) (α β : LieIdx N) :
    taylorCoeff 0 (fun t => ((NchiKer W χ X R).frame X ptSites linkSites t x e'' -
        extZero (NchiCirc χ X t R e''.2) (ptR x - midpt e'')) α β) = 0 := by
  rw [N_coef_start W hX hχ hR (by norm_num) x e'' α β]
  simp [Lib.Ward.tcM_term_zero W hX, YMFlow.Lib.Critical.ec]

theorem FNf_zero (W : LocalTerms N c Cj) (X : Lie N) (χ : ℝ → ℝ) {R : ℝ} (hR : 2 ≤ R) (i : Dir) (α β : LieIdx N) :
    FNf W X χ R 0 i α β = fun _ => 0 := by
  funext z; simp [FNf, hR]

theorem FNf_one (W : LocalTerms N c Cj) (X : Lie N) (χ : ℝ → ℝ) {R : ℝ} (hR : 2 ≤ R) (i : Dir) (α β : LieIdx N) :
    FNf W X χ R 1 i α β = FN1 W X χ R i α β := by
  funext z; simp [FNf, hR]

theorem FNf_two (W : LocalTerms N c Cj) (X : Lie N) (χ : ℝ → ℝ) {R : ℝ} (hR : 2 ≤ R) (i : Dir) (α β : LieIdx N) :
    FNf W X χ R 2 i α β = FN2 W X χ R i α β := by
  funext z; simp [FNf, hR]

theorem sum_dir_le {g : Dir → ℝ} (hg : ∀ i, 0 ≤ g i) (i : Dir) : g i ≤ ∑ i, g i :=
  Finset.single_le_sum (f := g) (fun i _ => hg i) (Finset.mem_univ i)

theorem N_main (W : LocalTerms N c Cj) (χ : ℝ → ℝ) (hχ : IsCutoff χ) :
    ∃ Cd Cs : ℕ → ℝ, (∀ m, 0 ≤ Cd m) ∧ (∀ k, 0 ≤ Cs k) ∧ ∀ X : Lie N, ‖X‖ ≤ 1 → ∀ C : ℕ → ℝ, SpinB W X C →
    (MdotKer X).mul (Kker W X) = 0 →
    ∃ FN : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ,
    (∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) (x : Pt ℤ) (e' : Link ℤ) (α β : LieIdx N),
      taylorCoeff j (fun t => ((NchiKer W χ X R).frame X ptSites linkSites t x e' -
        extZero (NchiCirc χ X t R e'.2) (ptR x - midpt e')) α β) = FN R j e'.2 α β (ptR x - midpt e')) ∧
    (∀ R j i' α β, ContDiff ℝ ∞ (FN R j i' α β)) ∧
    (∀ (m : ℕ) (R : ℝ), 2 ≤ R → ∀ (j : Fin 3) i' α β x,
      ‖iteratedFDeriv ℝ m (FN R j i' α β) x‖ ≤ Cd m * R ^ (-5 + 2 * (j : ℝ) - m)) ∧
    (∀ (k : ℕ) (R : ℝ), 2 ≤ R → ∀ (j : Fin 3) (x : Pt ℤ) (e' : Link ℤ) α β,
      (enorm4 (ptR x - midpt e') ≤ R / 2 ∨ 3 * R ≤ enorm4 (ptR x - midpt e')) →
        |taylorCoeff j (fun t => (NchiKer W χ X R).frame X ptSites linkSites t x e' α β)| ≤
          Cs k * R ^ (-(k : ℝ))) := by
  obtain ⟨B14, hB14n, hB14⟩ := sc_bound (fun i => sc_F1 hχ i) 4
  obtain ⟨B12, hB12n, hB12⟩ := sc_bound (fun i => sc_F1 hχ i) 2
  obtain ⟨B24, hB24n, hB24⟩ := sc_bound (fun i => sc_F2 hχ i) 4
  obtain ⟨B33, hB33n, hB33⟩ := sc_bound (sc_Hf hχ) 3
  have h14 : ∀ m k R, 2 ≤ R → ∀ y, ‖iteratedFDeriv ℝ (m + 4) (F1 χ R k) y‖ ≤ B14 m * R ^ ((1 : ℝ) - 4 - m) :=
    fun m k R hR y => by have := hB14 m k R hR y; rwa [Nat.cast_ofNat] at this
  have h12 : ∀ m k R, 2 ≤ R → ∀ y, ‖iteratedFDeriv ℝ (m + 2) (F1 χ R k) y‖ ≤ B12 m * R ^ ((1 : ℝ) - 2 - m) :=
    fun m k R hR y => by have := hB12 m k R hR y; rwa [Nat.cast_ofNat] at this
  have h24 : ∀ m k R, 2 ≤ R → ∀ y, ‖iteratedFDeriv ℝ (m + 4) (F2 χ R k) y‖ ≤ B24 m * R ^ ((3 : ℝ) - 4 - m) :=
    fun m k R hR y => by have := hB24 m k R hR y; rwa [Nat.cast_ofNat] at this
  have h33 : ∀ m (k : Dir × Dir) R, 2 ≤ R → ∀ y, ‖iteratedFDeriv ℝ (m + 3) (Hf χ R k.1 k.2) y‖ ≤
      B33 m * R ^ ((2 : ℝ) - 3 - m) :=
    fun m k R hR y => by have := hB33 m k R hR y; rwa [Nat.cast_ofNat] at this
  set nL : ℝ := ((Finset.univ : Finset (LieIdx N)).card : ℝ)
  set nD : ℝ := ((Finset.univ : Finset Dir).card : ℝ)
  have hnL : 0 ≤ nL := Nat.cast_nonneg _
  have hnD : 0 ≤ nD := Nat.cast_nonneg _
  have hKB := Lib.Ward.KB_nonneg (N := N)
  set WS : ℕ → ℝ := fun L => ∑ i, Wt W L i
  set WS' : ℕ → ℝ := fun L => ∑ i, Wt' W L i
  have hWS : ∀ L, 0 ≤ WS L := fun L => Finset.sum_nonneg fun i _ => Wt_nonneg W L i
  have hWS' : ∀ L, 0 ≤ WS' L := fun L => Finset.sum_nonneg fun i _ => Wt'_nonneg W L i
  set C1 : ℕ → ℝ := fun m => nL * (Lib.Ward.KB N * (B14 m * WS 4))
  set C2 : ℕ → ℝ := fun m => nL * (Lib.Ward.KB N * (B12 m * WS 2)) + nL * (Lib.Ward.KB N * (nD * (B33 m * WS' 3) + B24 m * WS 4))
  have hC1 : ∀ m, 0 ≤ C1 m := fun m => by
    have := hB14n m; have := hWS 4; positivity
  have hC2 : ∀ m, 0 ≤ C2 m := fun m => by
    have := hB12n m; have := hB24n m; have := hB33n m; have := hWS 2; have := hWS 4; have := hWS' 3
    positivity
  set Ds : ℕ → ℝ := fun k => ∑ i, ∑' e, YMFlow.Lib.Taylor.dom W (Lib.Laplace.eO i) e * (1 + ‖YMFlow.Lib.Misc.dv (Lib.Laplace.eO i) e‖) ^ (k + 4)
  have hDs0 : ∀ k i, 0 ≤ ∑' e, YMFlow.Lib.Taylor.dom W (Lib.Laplace.eO i) e * (1 + ‖YMFlow.Lib.Misc.dv (Lib.Laplace.eO i) e‖) ^ (k + 4) := fun k i =>
    tsum_nonneg fun e => mul_nonneg (YMFlow.Lib.Taylor.dom_nonneg W _ e) (by positivity)
  refine ⟨fun m => C1 m + C2 m, fun k => 384 * nL * Lib.Ward.KB N * 4 ^ k * Ds k,
    fun m => add_nonneg (hC1 m) (hC2 m),
    fun k => by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hDs0 k i; positivity,
    fun X hX C hS hP => ⟨FNf W X χ, ?_, ?_, ?_, ?_⟩⟩
  · intro R hR j x e' α β
    simp only [FNf, if_pos hR]
    fin_cases j
    · exact N_coef0 W hX hχ hR x e' α β
    · exact N_coef1 W hX hS hχ hR x e' α β
    · exact N_coef2 W hX hS hχ hR x e' α β
  · intro R j i' α β
    unfold FNf
    by_cases hR : 2 ≤ R
    · simp only [if_pos hR]
      fin_cases j
      · exact contDiff_const
      · exact (FN1_Bd W hX hχ hB14n h14 hR i' α β).1
      · exact (FN2_Bd W hX hχ hB12n hB24n hB33n h12 h24 h33 hR i' α β).1
    · simp only [if_neg hR]
      exact contDiff_const
  · intro m R hR j i' α β x
    have hp : ∀ s : ℝ, 0 < R ^ s := rpow_pos2 hR
    fin_cases j
    · show ‖iteratedFDeriv ℝ m (FNf W X χ R 0 i' α β) x‖ ≤ _
      rw [FNf_zero W X χ hR, iteratedFDeriv_fun_zero]
      simp only [Pi.zero_apply, norm_zero]
      exact mul_nonneg (add_nonneg (hC1 m) (hC2 m)) (hp _).le
    · show ‖iteratedFDeriv ℝ m (FNf W X χ R 1 i' α β) x‖ ≤ _
      rw [FNf_one W X χ hR]
      refine ((FN1_Bd W hX hχ hB14n h14 hR i' α β).2 m x).trans ?_
      beta_reduce
      have hW := sum_dir_le (fun i => Wt_nonneg W 4 i) i'
      have he : (1 : ℝ) - 4 - m = -5 + 2 * ((1 : ℕ) : ℝ) - m := by push_cast; ring
      rw [he]
      have := hB14n m
      calc nL * (Lib.Ward.KB N * (B14 m * R ^ (-5 + 2 * ((1 : ℕ) : ℝ) - m) * Wt W 4 i')) ≤
            C1 m * R ^ (-5 + 2 * ((1 : ℕ) : ℝ) - m) := by
            simp only [C1, WS]
            have := hp (-5 + 2 * ((1 : ℕ) : ℝ) - m)
            have h1 : B14 m * R ^ (-5 + 2 * ((1 : ℕ) : ℝ) - m) * Wt W 4 i' ≤
                B14 m * R ^ (-5 + 2 * ((1 : ℕ) : ℝ) - m) * ∑ i, Wt W 4 i :=
              mul_le_mul_of_nonneg_left hW (by positivity)
            calc nL * (Lib.Ward.KB N * (B14 m * R ^ (-5 + 2 * ((1 : ℕ) : ℝ) - m) * Wt W 4 i')) ≤
                nL * (Lib.Ward.KB N * (B14 m * R ^ (-5 + 2 * ((1 : ℕ) : ℝ) - m) * ∑ i, Wt W 4 i)) := by gcongr
              _ = _ := by ring
        _ ≤ (C1 m + C2 m) * R ^ (-5 + 2 * ((1 : ℕ) : ℝ) - m) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hC2 m)) (hp _).le
    · show ‖iteratedFDeriv ℝ m (FNf W X χ R 2 i' α β) x‖ ≤ _
      rw [FNf_two W X χ hR]
      refine ((FN2_Bd W hX hχ hB12n hB24n hB33n h12 h24 h33 hR i' α β).2 m x).trans ?_
      beta_reduce
      have hW2 := sum_dir_le (fun i => Wt_nonneg W 2 i) i'
      have hW4 := sum_dir_le (fun i => Wt_nonneg W 4 i) i'
      have hW3 := sum_dir_le (fun i => Wt'_nonneg W 3 i) i'
      have e1 : (1 : ℝ) - 2 - m = -5 + 2 * ((2 : ℕ) : ℝ) - m := by push_cast; ring
      have e2 : (2 : ℝ) - 3 - m = -5 + 2 * ((2 : ℕ) : ℝ) - m := by push_cast; ring
      have e3 : (3 : ℝ) - 4 - m = -5 + 2 * ((2 : ℕ) : ℝ) - m := by push_cast; ring
      rw [e1, e2, e3]
      set r := R ^ (-5 + 2 * ((2 : ℕ) : ℝ) - m)
      have hr : 0 < r := hp _
      have := hB12n m; have := hB24n m; have := hB33n m
      calc nL * (Lib.Ward.KB N * (B12 m * r * Wt W 2 i')) + nL * (Lib.Ward.KB N * (nD * (B33 m * r * Wt' W 3 i') +
            B24 m * r * Wt W 4 i')) ≤ C2 m * r := by
            simp only [C2, WS, WS']
            have k1 : B12 m * r * Wt W 2 i' ≤ B12 m * r * ∑ i, Wt W 2 i :=
              mul_le_mul_of_nonneg_left hW2 (by positivity)
            have k2 : B33 m * r * Wt' W 3 i' ≤ B33 m * r * ∑ i, Wt' W 3 i :=
              mul_le_mul_of_nonneg_left hW3 (by positivity)
            have k3 : B24 m * r * Wt W 4 i' ≤ B24 m * r * ∑ i, Wt W 4 i :=
              mul_le_mul_of_nonneg_left hW4 (by positivity)
            calc nL * (Lib.Ward.KB N * (B12 m * r * Wt W 2 i')) + nL * (Lib.Ward.KB N * (nD * (B33 m * r * Wt' W 3 i') +
                  B24 m * r * Wt W 4 i')) ≤ nL * (Lib.Ward.KB N * (B12 m * r * ∑ i, Wt W 2 i)) +
                  nL * (Lib.Ward.KB N * (nD * (B33 m * r * ∑ i, Wt' W 3 i) + B24 m * r * ∑ i, Wt W 4 i)) := by
                  gcongr
              _ = _ := by ring
        _ ≤ (C1 m + C2 m) * r := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hC1 m)) hr.le
  · intro k R hR j x e' α β hz
    refine (N_decay W hX hP hχ hR (by omega) k x e' α β hz).trans ?_
    have hD := sum_dir_le (hDs0 k) e'.2
    have hRk := rpow_pos2 hR (-(k : ℝ))
    have hK0 : (0 : ℝ) ≤ 384 * nL * Lib.Ward.KB N * 4 ^ k := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hK0) hRk.le

end YMFlow.M3.Proofs.Insert
