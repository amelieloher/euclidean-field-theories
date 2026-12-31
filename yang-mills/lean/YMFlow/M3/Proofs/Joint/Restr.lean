module

public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Resolvent.RX1

/-!
# x.joint, helper: `Ĩ₀φ` restricts to `φ` on `ℤ⁴` (clause (7), B:433)

`S∘` vanishes on the rows of `bℤ⁴`, hence so does `𝒟∘⁺ = S∘𝒟∘*` and every product `𝒟∘⁺G`; and `𝓘₀(by,y') = [y = y']`
at `t⁰` (the cell of `by` is that of `y`, and `Υ(x,x) = 1`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Taylor

variable {N : ℕ}

/-- A product whose left factor vanishes on a row vanishes on that row. -/
theorem mul_row_zero {S S' S'' : Type} (F : TKer N S S') (G : TKer N S' S'') (s : S)
    (h : ∀ n s', F n s s' = 0) (n : Fin 3) (s'' : S'') : F.mul G n s s'' = 0 := by
  unfold TKer.mul
  simp [h]

theorem cellBaseZ_coarseZ {b : ℕ} (hb : b ≠ 0) (y : Pt ℤ) : cellBaseZ b (coarseZ b y) = coarseZ b y := by
  funext i
  simp only [cellBaseZ, coarseZ]
  rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast hb)]

theorem Upsilon_self (X : Lie N) (t : ℝ) (x : Dir → ℝ) : Upsilon X t x x = 1 := by
  simp [Upsilon]

theorem finePtSites_pos_coarseZ {b : ℕ} (hb : b ≠ 0) (y : Pt ℤ) :
    (finePtSites b).pos (coarseZ b y) = ptR y := by
  funext i
  simp only [finePtSites, ptR, coarseZ, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- `𝓘₀(by,y') = [n = 0 ∧ y = y']`. -/
theorem IzeroKer_coarseZ {ε : ℝ} (K : Construction N ε) (X : Lie N) (n : Fin 3) (y y' : Pt ℤ) :
    IzeroKer K X n (coarseZ K.b y) y' = if n = 0 ∧ y = y' then 1 else 0 := by
  have hb : K.b ≠ 0 := by have := K.three_le_b; omega
  have hinj := YMFlow.Lib.Misc.coarseZ_injective hb
  unfold IzeroKer
  by_cases hy : y = y'
  · subst hy
    simp only [cellBaseZ_coarseZ hb, if_true, and_true, finePtSites_pos_coarseZ hb, Upsilon_self]
    have h := tcM_const (1 : LieEnd N) n
    ext α β
    have h2 := congrFun (congrFun h α) β
    simp only [tcM] at h2
    rw [h2]
    by_cases hn : n = 0
    · subst hn; simp
    · have hn' : (n : ℕ) ≠ 0 := fun h => hn (Fin.ext h)
      simp [hn, hn']
  · have h1 : ¬ cellBaseZ K.b (coarseZ K.b y) = coarseZ K.b y' := by
      rw [cellBaseZ_coarseZ hb]; exact fun h => hy (hinj h)
    simp only [h1, if_false, hy, and_false]
    rfl

/-- **`Ĩ₀φ` restricts to `φ` on `ℤ⁴`**: for every `I0` with `𝓘₀`'s values on `bℤ⁴`. -/
theorem Itilde0Of_coarseZ {ε : ℝ} (K : Construction N ε) (X : Lie N) (I0 So : TKer N (Pt ℤ) (Pt ℤ))
    (Go I : TKer N (Link ℤ) (Link ℤ)) (hSo : ∀ n x x', InCoarseZ K.b x ∨ InCoarseZ K.b x' → So n x x' = 0)
    (hI0 : ∀ (n : Fin 3) (y y' : Pt ℤ), I0 n (coarseZ K.b y) y' = if n = 0 ∧ y = y' then 1 else 0)
    (n : Fin 3) (y y' : Pt ℤ) :
    Itilde0Of K X I0 So Go I n (coarseZ K.b y) y' = if n = 0 ∧ y = y' then 1 else 0 := by
  have hD : ∀ m z, DcircPlus K X So m (coarseZ K.b y) z = 0 := fun m z =>
    mul_row_zero _ _ _ (fun m' w => hSo m' _ w (Or.inl (YMFlow.Lib.Resolvent.inCoarseZ_coarseZ _ y))) m z
  unfold Itilde0Of
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, mul_row_zero _ _ _ hD, hI0, sub_zero]

theorem Itilde0_coarseZ {ε : ℝ} (K : Construction N ε) (X : Lie N) (So : TKer N (Pt ℤ) (Pt ℤ))
    (Go I : TKer N (Link ℤ) (Link ℤ)) (hSo : ∀ n x x', InCoarseZ K.b x ∨ InCoarseZ K.b x' → So n x x' = 0)
    (n : Fin 3) (y y' : Pt ℤ) :
    Itilde0 K X So Go I n (coarseZ K.b y) y' = if n = 0 ∧ y = y' then 1 else 0 :=
  Itilde0Of_coarseZ K X _ So Go I hSo (IzeroKer_coarseZ K X) n y y'

end YMFlow.M3.Proofs.Joint
