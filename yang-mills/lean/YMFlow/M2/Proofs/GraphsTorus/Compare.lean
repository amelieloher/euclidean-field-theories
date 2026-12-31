module

public import YMFlow.M2.Proofs.GraphsTorus.Induct
public import YMFlow.M2.Proofs.GraphsTorus.Out
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# GraphsTorus: the outputs on the torus against those of `ℤ⁴`

`S_{J^Λ} P_L W = P_L S_J W` (x.heatops `PerOps`); at a tuple `s` with `2 diam s ≤ L_c`,
`|P_L S_J W(π s) - S_J U(s)| ≤ |P_L V(π s) - V(s)| + |S_J (W - U)(s)|` with `V = S_J W`, both small
(`perCK_close`, x.heatops `Subst`). Summed over the times `k ≤ ⌊3j/2⌋` this compares `heatOut`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GraphsTorus

open YMFlow YMFlow.M2

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}
variable {c₀ C₀ r g gE m : ℝ} {Γ J : Link ℤ → Link ℤ → ℝ} {ΓT : Link (Torus Lf) → Link (Torus Lf) → ℝ}
  {JT : Link (Torus Lf) → Link (Torus Lc) → ℝ}

/-- The coefficient of one substituted kernel. -/
theorem coef_close (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) {mS : ℝ} (hmS0 : 0 ≤ mS)
    (hmS : lineNorm (posZ b) (posZ b ∘ Sum.inr) r (slotS (fun x c => J x.1 c)) ≤ ENNReal.ofReal mS)
    {d : ℕ} (hd : 1 ≤ d) {W U : MKern (FineZ b) (Link ℤ) N d} (hW : Good b Lc Lf r W) {B e : ℝ} (hB0 : 0 ≤ B)
    (he0 : 0 ≤ e) (hU : kernANorm (posZ b) r U ≤ ENNReal.ofReal B)
    (hWU : kernANorm (posZ b) r (fun u => W u - U u) ≤ ENNReal.ofReal (e * Real.exp (-(r * (Lf : ℝ) / 2))))
    (s : Fin d → Link ℤ × LieIdx N) (hs : 2 * tupleDiam (fun i => (s i).1) ≤ (Lc : ℕ)) :
    |MKern.substJ (fun x c => JT x.1 c) (perMK b Lc Lf W) (fun i => (projLink Lc (s i).1, (s i).2)) -
        MKern.substJ (fun x c => J x.1 c) U s| ≤
      mS ^ d * ((B + 2 * e) * Real.exp (-(r * (Lf : ℝ) / 2))) := by
  set ε := Real.exp (-(r * (Lf : ℝ) / 2))
  have hε : 0 ≤ ε := (Real.exp_pos _).le
  have hops := X.hO.2.2.2.2.2.2.1 b Lc Lf c₀ C₀ r Γ J ΓT JT X.per X.hr
  have hsub := X.hO.2.2.1 (FineZ b) (Link ℤ) ℤ (posZ b) r (fun x c => J x.1 c)
  have hmS' : lineNorm (posZ b) (posZ b ∘ Sum.inr) r (slotS (fun x c => J x.1 c)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmS
  have hUt : kernANorm (posZ b) r U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU
  rw [(hops.1 d W hW.1 hW.2).2]
  set V := MKern.substJ (fun x c => J x.1 c) W
  have hV : CPerInv Lc V := cPerInv_subst X.hL (fun v e f => (X.per.2.2.2.2.1 v e f).2) hW.1
  have hmSd : lineNorm (posZ b) (posZ b ∘ Sum.inr) r (slotS (fun x c => J x.1 c)) ^ d ≤ ENNReal.ofReal (mS ^ d) := by
    rw [ENNReal.ofReal_pow hmS0]; exact pow_le_pow_left' hmS d
  have hWn : kernANorm (posZ b) r W ≤ ENNReal.ofReal (B + e) := by
    refine (kernANorm_le_of_sub _ r W U).trans ((add_le_add hU (hWU.trans (ENNReal.ofReal_le_ofReal ?_))).trans
      (ENNReal.ofReal_add hB0 he0).symm.le)
    have hLf : (0 : ℝ) ≤ (Lf : ℝ) := Nat.cast_nonneg _
    have : ε ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg X.hr hLf; linarith)
    nlinarith
  have hVn : kernANorm (posZ b ∘ Sum.inr) r V ≤ ENNReal.ofReal (mS ^ d * (B + e)) :=
    ((hsub d W X.hr).1.trans (mul_le_mul' hmSd hWn)).trans (ENNReal.ofReal_mul (by positivity)).symm.le
  have h1 := (perCK_close X.hL X.hr hd V hV s hs).trans (mul_le_mul' le_rfl hVn)
  rw [← ENNReal.ofReal_mul hε] at h1
  have h1' := Lib.Misc.abs_le_of_enorm_le (by positivity) h1
  have e2 : V s - MKern.substJ (fun x c => J x.1 c) U s = MKern.substJ (fun x c => J x.1 c) (fun u => W u - U u) s :=
    (substJ_sub _ s ((hsub d W X.hr).2 hmS' hW.2 s) ((hsub d U X.hr).2 hmS' hUt s)).symm
  have h2 : ‖V s - MKern.substJ (fun x c => J x.1 c) U s‖ₑ ≤ ENNReal.ofReal (mS ^ d * (e * ε)) := by
    rw [e2]
    refine (Lib.Resolvent.enorm_le_kernANorm _ X.hr hd _ s).trans (((hsub d _ X.hr).1.trans (mul_le_mul' hmSd hWU)).trans
      (ENNReal.ofReal_mul (by positivity)).symm.le)
  have h2' := Lib.Misc.abs_le_of_enorm_le (by positivity) h2
  calc |perCK Lc V (fun i => (projLink Lc (s i).1, (s i).2)) - MKern.substJ (fun x c => J x.1 c) U s|
      ≤ |perCK Lc V (fun i => (projLink Lc (s i).1, (s i).2)) - V s| +
          |V s - MKern.substJ (fun x c => J x.1 c) U s| := abs_sub_le _ _ _
    _ ≤ ε * (mS ^ d * (B + e)) + mS ^ d * (e * ε) := add_le_add h1' h2'
    _ = mS ^ d * ((B + 2 * e) * ε) := by ring

/-- **The comparison of the outputs** `heatOut` of one weight and degree. -/
theorem heatOut_close (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) {mS : ℝ} (hmS0 : 0 ≤ mS)
    (hmS : lineNorm (posZ b) (posZ b ∘ Sum.inr) r (slotS (fun x c => J x.1 c)) ≤ ENNReal.ofReal mS)
    {Y : ℕ → (d : ℕ) → MKern (FineZ b) (Link ℤ) N d} {YT : ℕ → (d : ℕ) → MKern (FreeT b Lf) (Link (Torus Lc)) N d}
    {jj l : ℕ} (hl : 1 ≤ l) {Kc : ℕ} (hK : heatKmax jj ≤ Kc) {B e : ℝ} (hB0 : 0 ≤ B) (he0 : 0 ≤ e)
    (hW : ∀ a ≤ Kc, ∃ W, Good b Lc Lf r W ∧
      kernANorm (posZ b) r (fun u => W u - heatU (gamF b Γ) Y jj a l u) ≤
        ENNReal.ofReal (e * Real.exp (-(r * (Lf : ℝ) / 2))) ∧
      heatU (gamT b ΓT) YT jj a l = perMK b Lc Lf W)
    (hU : ∀ a ≤ Kc, kernANorm (posZ b) r (heatU (gamF b Γ) Y jj a l) ≤ ENNReal.ofReal B)
    (s : Fin l → Link ℤ × LieIdx N) (hs : 2 * tupleDiam (fun i => (s i).1) ≤ (Lc : ℕ)) :
    |heatOut (gamT b ΓT) (fun x c => JT x.1 c) YT jj l (fun i => (projLink Lc (s i).1, (s i).2)) -
        heatOut (gamF b Γ) (fun x c => J x.1 c) Y jj l s| ≤
      (l.factorial : ℝ) * (((Kc : ℝ) + 1) * (mS ^ l * ((B + 2 * e) * Real.exp (-(r * (Lf : ℝ) / 2))))) := by
  set β := mS ^ l * ((B + 2 * e) * Real.exp (-(r * (Lf : ℝ) / 2)))
  have hβ : 0 ≤ β := by positivity
  simp only [heatOut]
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (heatKmax jj + 1),
      |MKern.substJ (fun x c => JT x.1 c) (heatU (gamT b ΓT) YT jj k l) (fun i => (projLink Lc (s i).1, (s i).2)) -
        MKern.substJ (fun x c => J x.1 c) (heatU (gamF b Γ) Y jj k l) s| ≤ β := by
    intro k hk
    have hk' : k ≤ Kc := by have := Finset.mem_range.1 hk; omega
    obtain ⟨W, hW1, hW2, hW3⟩ := hW k hk'
    rw [hW3]
    exact coef_close X hmS0 hmS hl hW1 hB0 he0 (hU k hk') hW2 s hs
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hβ
  have : ((heatKmax jj + 1 : ℕ) : ℝ) ≤ (Kc : ℝ) + 1 := by exact_mod_cast (by omega : heatKmax jj + 1 ≤ Kc + 1)
  exact this

end YMFlow.M2.Proofs.GraphsTorus
