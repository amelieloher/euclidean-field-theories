module

public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Proofs.Rows.Sum
public import YMFlow.M1.Proofs.Rows.Esum
public import YMFlow.M1.Proofs.Rows.Wsum

/-!
# Statement 5.6 for one flow and one level (the parts)

The clauses of `Rows.Stmt` for a flow `F`, a level `m` and admissible data `d` (Statement 2.16) whose
family is `F.Wterm m hm`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.Rows

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The constant of the statement. -/
def Crow (c Cw : ℝ) : ℝ :=
  4 * (4 * 2 ^ 4 * (13).factorial * Real.exp c / c ^ 13) * Cw + Econst c

theorem hasSum_rows {C'j : ℕ → ℝ} (F : Flow K) (m : ℕ) (hm : F.Def m)
    (d : AdmissibleData N K.c K.C C'j (F.side m) (F.βs m) (F.energyAt m hm))
    (hWa : d.W.a = F.Wterm m hm) (hWt : ∀ U, F.Wt m hm U = torusSum (F.Wterm m hm) U)
    (hflat : ∀ Y, F.Wterm m hm Y 1 = 0) (U : Field (Torus (F.side m)) (SU N)) :
    HasSum (fun i => F.rowTerm m hm i U) (F.S m hm U - F.S m hm 1) := by
  have hs0 : ∑' Y : Finset (Link ℤ), ENNReal.ofReal (Real.exp (K.c * (dOrigin Y : ℝ))) *
      cNorm (F.Wterm m hm Y) Y 0 ≤ ENNReal.ofReal (C'j 0) := by
    have := d.W.summable 0
    rwa [hWa] at this
  have h1 := hasSum_W K.c_pos (F.βs m) (F.Wterm m hm) hflat hs0 U
  have h2 : HasSum (fun X : Finset (Link (Torus (F.side m))) => (F.adm m hm).E X U)
      (∑ X, (F.adm m hm).E X U) := hasSum_fintype _
  have h3 := HasSum.sum (f := fun i => F.rowTerm m hm i U) h1 h2
  convert h3 using 1
  have hW1 : F.Wt m hm (1 : Field (Torus (F.side m)) (SU N)) = 0 := by
    simp [Flow.Wt]
  have hE1 : F.Em m hm (1 : Field (Torus (F.side m)) (SU N)) = 0 := by
    simp [Flow.Em, (F.adm m hm).E_flat]
  simp only [Flow.S, hW1, hE1, hWt]
  simp [Flow.Em]

theorem flat_rows (F : Flow K) (m : ℕ) (hm : F.Def m) (i : RowIdx (F.side m)) : F.rowTerm m hm i 1 = 0 := by
  rcases i with xX | X
  · show F.βs m * (torusTerm (F.Wterm m hm xX.2) xX.1 (1 : Field (Torus (F.side m)) (SU N)) -
      torusTerm (F.Wterm m hm xX.2) xX.1 (1 : Field (Torus (F.side m)) (SU N))) = 0
    rw [sub_self, mul_zero]
  · exact (F.adm m hm).E_flat X

theorem dep_rows {C'j : ℕ → ℝ} (F : Flow K) (m : ℕ) (hm : F.Def m)
    (d : AdmissibleData N K.c K.C C'j (F.side m) (F.βs m) (F.energyAt m hm))
    (hWa : d.W.a = F.Wterm m hm) (i : RowIdx (F.side m)) :
    DependsOn (F.rowTerm m hm i) (rowSupp i : Set (Link (Torus (F.side m)))) := by
  rcases i with p | X
  · have := d.W.dep p.2
    rw [hWa] at this
    exact termFn_dependsOn (F.βs m) this p.1
  · exact (F.adm m hm).E_dep X

theorem ck_rows {C'j : ℕ → ℝ} (F : Flow K) (m : ℕ) (hm : F.Def m)
    (d : AdmissibleData N K.c K.C C'j (F.side m) (F.βs m) (F.energyAt m hm))
    (hWa : d.W.a = F.Wterm m hm) (i : RowIdx (F.side m)) :
    IsCk 6 (F.rowTerm m hm i) (rowSupp i) := by
  rcases i with p | X
  · have h1 := d.W.dep p.2
    have h2 := d.W.smooth p.2
    rw [hWa] at h1 h2
    exact termFn_isCk (F.βs m) h1 h2 p.1
  · exact (F.adm m hm).E_smooth X

theorem rows_bounds {C'j : ℕ → ℝ} (hCj6 : 0 < C'j 6) (hc1 : K.c ≤ 1) (F : Flow K) (m : ℕ)
    (hm : F.Def m)
    (d : AdmissibleData N K.c K.C C'j (F.side m) (F.βs m) (F.energyAt m hm))
    (hWa : d.W.a = F.Wterm m hm) (e : Link (Torus (F.side m))) :
    (∑' i, if e ∈ rowSupp i then
          ENNReal.ofReal ((1 + (sdiam (rowSupp i) : ℝ)) ^ 9) *
            (supDeriv (F.rowTerm m hm i) (rowSupp i) 1 + supDeriv (F.rowTerm m hm i) (rowSupp i) 2)
        else 0) ≤ ENNReal.ofReal (Crow K.c (C'j 6) * F.βs m) ∧
      ∀ j : ℕ, j ≤ 6 →
        (∑' i, if e ∈ rowSupp i then supDeriv (F.rowTerm m hm i) (rowSupp i) j else 0) ≤
          ENNReal.ofReal (Crow K.c (C'j 6) * F.βs m ^ 2) := by
  have hβ : 3 ≤ F.βs m := (F.adm m hm).three_le
  have hdep : ∀ Y, DependsOn (F.Wterm m hm Y) (Y : Set (Link ℤ)) := fun Y => by
    have := d.W.dep Y
    rwa [hWa] at this
  have hsm : ∀ Y, IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (F.Wterm m hm Y) Y := fun Y => by
    have := d.W.smooth Y
    rwa [hWa] at this
  have hs6 : ∑' Y : Finset (Link ℤ), ENNReal.ofReal (Real.exp (K.c * (dOrigin Y : ℝ))) *
      cNorm (F.Wterm m hm Y) Y 6 ≤ ENNReal.ofReal (C'j 6) := by
    have := d.W.summable 6
    rwa [hWa] at this
  have hW := W_rows e K.c_pos (by linarith : 0 < F.βs m) (fun Y => cNorm (F.Wterm m hm Y) Y 6)
    (fun p j => supDeriv (F.rowTerm m hm (Sum.inl p)) (rowSupp (Sum.inl p)) j)
    (fun p j hj => supDeriv_termFn_le (by linarith : 0 < F.βs m) (hdep p.2) (hsm p.2) p.1 hj) hs6
  have hE := E_rows (Finset.univ.filter fun X : Finset (Link (Torus (F.side m))) => e ∈ X)
    (fun X => sdiam X) (fun X j => supDeriv ((F.adm m hm).E X) X j) K.c_pos hc1 hβ
    (F.adm m hm).tau_bounds.1 (fun j hj => (F.adm m hm).E_bound e j hj)
  have hsplit : ∀ G : RowIdx (F.side m) → ℝ≥0∞, ∑' i, G i = ∑' p, G (Sum.inl p) + ∑' X, G (Sum.inr X) :=
    fun G => Summable.tsum_sum ENNReal.summable ENNReal.summable
  have hEsum : ∀ G : Finset (Link (Torus (F.side m))) → ℝ≥0∞,
      ∑' X, (if e ∈ X then G X else 0) = ∑ X ∈ Finset.univ.filter (fun X => e ∈ X), G X := by
    intro G
    rw [tsum_fintype, Finset.sum_filter]
  have hCw : 0 < C'j 6 := hCj6
  have hP : 0 ≤ 4 * 2 ^ 4 * ((13).factorial : ℝ) * Real.exp K.c / K.c ^ 13 := by
    have := K.c_pos
    positivity
  have hEc : 0 ≤ Econst K.c := by
    have := K.c_pos
    unfold Econst
    positivity
  set P : ℝ := 4 * 2 ^ 4 * ((13).factorial : ℝ) * Real.exp K.c / K.c ^ 13 with hPdef
  have hβ0 : 0 ≤ F.βs m := by linarith
  constructor
  · rw [hsplit]
    have hE1 : ∑' X : Finset (Link (Torus (F.side m))), (if e ∈ rowSupp (Sum.inr X) then
          ENNReal.ofReal ((1 + (sdiam (rowSupp (Sum.inr X)) : ℝ)) ^ 9) *
            (supDeriv (F.rowTerm m hm (Sum.inr X)) (rowSupp (Sum.inr X)) 1 +
              supDeriv (F.rowTerm m hm (Sum.inr X)) (rowSupp (Sum.inr X)) 2) else 0) ≤
        ENNReal.ofReal (Econst K.c * F.βs m) :=
      (hEsum (fun X => ENNReal.ofReal ((1 + (sdiam X : ℝ)) ^ 9) *
        (supDeriv ((F.adm m hm).E X) X 1 + supDeriv ((F.adm m hm).E X) X 2))).le.trans hE.1
    refine (add_le_add hW.1 hE1).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    unfold Crow
    ring
  · intro j hj
    rw [hsplit]
    have hE1 : ∑' X : Finset (Link (Torus (F.side m))), (if e ∈ rowSupp (Sum.inr X) then
          supDeriv (F.rowTerm m hm (Sum.inr X)) (rowSupp (Sum.inr X)) j else 0) ≤
        ENNReal.ofReal (Econst K.c * F.βs m ^ 2) :=
      (hEsum (fun X => supDeriv ((F.adm m hm).E X) X j)).le.trans (hE.2 j hj)
    refine (add_le_add (hW.2 j hj) hE1).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold Crow
    rw [← hPdef]
    have h1 : F.βs m ≤ F.βs m ^ 2 := by nlinarith
    have h2 : 0 ≤ P * C'j 6 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2, mul_nonneg h2 (sq_nonneg (F.βs m))]

end YMFlow.M1.Rows
