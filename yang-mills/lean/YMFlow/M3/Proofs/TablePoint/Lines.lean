module

public import YMFlow.M3.Proofs.TablePoint.GenJets

/-!
# x.table.point, helper: the coefficients of the lines and their jets

The coefficients of `𝔷⁰, 𝔷¹, 𝔷²` of `4π²S̊_R`, `4π²G̊_R`, `4π²𝒢̇`, `4π²G̊^χ` and `4π²G̊^χ_x` as real functions of the
position, written as Comp's `lines` writes their jets (`zvC Z n` is the jet of the coefficient of `𝔷ⁿ`, zero for
`n ≥ 3`); each has that jet at `x`, in every pair of directions.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TablePoint

open YMFlow YMFlow.M3.Table

open scoped ContDiff

/-- The jet of the coefficient of `𝔷ⁿ`. -/
def zvC (Z : ZV) : ℕ → Jet
  | 0 => Z.z0
  | 1 => Z.z1
  | 2 => Z.z2
  | _ => Jet.zero

/-- `|y|²`, as Comp writes it. -/
def rF (y : Dir → ℝ) : ℝ := y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + y 3 * y 3

/-- `𝔮(y)`, as Comp writes it. -/
def qF (y : Dir → ℝ) : ℝ := y 0 * y 0 + y 1 * y 1 + ((-1 : ℚ) : ℝ) * (y 2 * y 2 + y 3 * y 3)

/-- `w = |y|²/64 + 𝔮ς/48`. -/
def wpF (R : ℝ) (y : Dir → ℝ) : ℝ := ((1 / 64 : ℚ) : ℝ) * rF y + ((1 / 48 : ℚ) : ℝ) * (qF y * varsig R y)

/-- The coefficients of `4π²S̊_R`. -/
def ScF (R : ℝ) : ℕ → (Dir → ℝ) → ℝ
  | 0 => fun y => (esq y)⁻¹
  | 2 => fun y => ((-1 : ℚ) : ℝ) * wpF R y
  | _ => fun _ => 0

/-- The coefficients of `4π²G̊_R`, entry `(a,b)`. -/
def GcF (R : ℝ) (a b : Fin 4) : ℕ → (Dir → ℝ) → ℝ
  | 0 => fun y => ((dl a.val b.val : ℚ) : ℝ) * (esq y)⁻¹
  | 1 => fun y => ((-om a.val b.val : ℚ) : ℝ) * varsig R y
  | 2 => fun y => ((-dl a.val b.val : ℚ) : ℝ) * wpF R y + ((om2 a.val b.val / 4 : ℚ) : ℝ) * (rF y * varsig R y) +
      ((-om2 a.val b.val / 6 : ℚ) : ℝ) * rF y + ((1 / 12 : ℚ) : ℝ) * (perpV y a * perpV y b)
  | _ => fun _ => 0

/-- The coefficients of `4π²𝒢̇`, entry `(a,b)`. -/
def GdF (a b : Fin 4) : ℕ → (Dir → ℝ) → ℝ
  | 1 => fun _ => ((om a.val b.val : ℚ) : ℝ)
  | 2 => fun y => ((dl a.val b.val / 48 : ℚ) : ℝ) * qF y + ((-om2 a.val b.val / 4 : ℚ) : ℝ) * rF y
  | _ => fun _ => 0

/-- The coefficients of `4π²G̊^χ`, entry `(a,b)`. -/
def GhF (χ : ℝ → ℝ) (R : ℝ) (a b : Fin 4) : ℕ → (Dir → ℝ) → ℝ
  | 1 => fun y => kF χ R 1 y * (y a * perpV y b + ((-1 : ℚ) : ℝ) * (perpV y a * y b))
  | 2 => fun y => ((-1 / 12 : ℚ) : ℝ) * (kF χ R 1 y * rF y * y a * y b)
  | _ => fun _ => 0

/-- The coefficients of `4π²G̊^χ_x`, entry `(a,b)`. -/
def GxF (χ : ℝ → ℝ) (R : ℝ) (x : Dir → ℝ) (a b : Fin 4) (n : ℕ) (y : Dir → ℝ) : ℝ :=
  GhF χ R a b n y + ((-1 : ℚ) : ℝ) * ((chiR χ R y - chiR χ R x) * GdF a b n y)

variable {χ : ℝ → ℝ} (R : ℝ) {x : Dir → ℝ} (i k : Option (Fin 4))

section

variable (χ)

theorem jet_r (hx : x ∈ U0) :
    JetOf (envOf χ R x) x (optDir i) (optDir k) rF
      (jY (i.map Fin.val) (k.map Fin.val) 0 * jY (i.map Fin.val) (k.map Fin.val) 0 +
        jY (i.map Fin.val) (k.map Fin.val) 1 * jY (i.map Fin.val) (k.map Fin.val) 1 +
        jY (i.map Fin.val) (k.map Fin.val) 2 * jY (i.map Fin.val) (k.map Fin.val) 2 +
        jY (i.map Fin.val) (k.map Fin.val) 3 * jY (i.map Fin.val) (k.map Fin.val) 3) :=
  have Y := fun a : Fin 4 => jet_Y χ R i k hx a
  ((((Y 0).mul hx (Y 0)).add hx ((Y 1).mul hx (Y 1))).add hx ((Y 2).mul hx (Y 2))).add hx ((Y 3).mul hx (Y 3))

theorem jet_q (hx : x ∈ U0) :
    JetOf (envOf χ R x) x (optDir i) (optDir k) qF
      (jY (i.map Fin.val) (k.map Fin.val) 0 * jY (i.map Fin.val) (k.map Fin.val) 0 +
        jY (i.map Fin.val) (k.map Fin.val) 1 * jY (i.map Fin.val) (k.map Fin.val) 1 +
        Jet.smul (-1) (jY (i.map Fin.val) (k.map Fin.val) 2 * jY (i.map Fin.val) (k.map Fin.val) 2 +
          jY (i.map Fin.val) (k.map Fin.val) 3 * jY (i.map Fin.val) (k.map Fin.val) 3)) :=
  have Y := fun a : Fin 4 => jet_Y χ R i k hx a
  (((Y 0).mul hx (Y 0)).add hx ((Y 1).mul hx (Y 1))).add hx
    (JetOf.smul hx (-1) (((Y 2).mul hx (Y 2)).add hx ((Y 3).mul hx (Y 3))))

theorem jet_wp (hR : 0 < R) (hx : x ∈ U0) :
    JetOf (envOf χ R x) x (optDir i) (optDir k) (wpF R)
      (Jet.smul (1 / 64) (jY (i.map Fin.val) (k.map Fin.val) 0 * jY (i.map Fin.val) (k.map Fin.val) 0 +
        jY (i.map Fin.val) (k.map Fin.val) 1 * jY (i.map Fin.val) (k.map Fin.val) 1 +
        jY (i.map Fin.val) (k.map Fin.val) 2 * jY (i.map Fin.val) (k.map Fin.val) 2 +
        jY (i.map Fin.val) (k.map Fin.val) 3 * jY (i.map Fin.val) (k.map Fin.val) 3) +
       Jet.smul (1 / 48) ((jY (i.map Fin.val) (k.map Fin.val) 0 * jY (i.map Fin.val) (k.map Fin.val) 0 +
        jY (i.map Fin.val) (k.map Fin.val) 1 * jY (i.map Fin.val) (k.map Fin.val) 1 +
        Jet.smul (-1) (jY (i.map Fin.val) (k.map Fin.val) 2 * jY (i.map Fin.val) (k.map Fin.val) 2 +
          jY (i.map Fin.val) (k.map Fin.val) 3 * jY (i.map Fin.val) (k.map Fin.val) 3)) *
          jS (i.map Fin.val) (k.map Fin.val))) :=
  (JetOf.smul hx _ (jet_r χ R i k hx)).add hx
    (JetOf.smul hx _ ((jet_q χ R i k hx).mul hx (jet_S χ R i k hR hx)))

theorem jet_Sc (hR : 0 < R) (hx : x ∈ U0) (n : ℕ) :
    JetOf (envOf χ R x) x (optDir i) (optDir k) (ScF R n) (zvC (lines (i.map Fin.val) (k.map Fin.val)).S n) := by
  match n with
  | 0 => exact jet_W χ R i k hx
  | 1 => exact JetOf.zero hx
  | 2 => exact JetOf.smul hx (-1) (jet_wp χ R i k hR hx)
  | n + 3 => exact JetOf.zero hx

theorem jet_Gc (hR : 0 < R) (hx : x ∈ U0) (a b : Fin 4) (n : ℕ) :
    JetOf (envOf χ R x) x (optDir i) (optDir k) (GcF R a b n)
      (zvC ((lines (i.map Fin.val) (k.map Fin.val)).G a.val b.val) n) := by
  match n with
  | 0 => exact JetOf.smul hx _ (jet_W χ R i k hx)
  | 1 => exact JetOf.smul hx _ (jet_S χ R i k hR hx)
  | 2 =>
    exact (((JetOf.smul hx _ (jet_wp χ R i k hR hx)).add hx
      (JetOf.smul hx _ ((jet_r χ R i k hx).mul hx (jet_S χ R i k hR hx)))).add hx
      (JetOf.smul hx _ (jet_r χ R i k hx))).add hx
      (JetOf.smul hx _ ((jet_perp χ R i k hx a).mul hx (jet_perp χ R i k hx b)))
  | n + 3 => exact JetOf.zero hx

theorem jet_Gd (hx : x ∈ U0) (a b : Fin 4) (n : ℕ) :
    JetOf (envOf χ R x) x (optDir i) (optDir k) (GdF a b n)
      (zvC (⟨Jet.zero, Jet.const (om a.val b.val),
        Jet.smul (dl a.val b.val / 48) (jY (i.map Fin.val) (k.map Fin.val) 0 * jY (i.map Fin.val) (k.map Fin.val) 0 +
        jY (i.map Fin.val) (k.map Fin.val) 1 * jY (i.map Fin.val) (k.map Fin.val) 1 +
        Jet.smul (-1) (jY (i.map Fin.val) (k.map Fin.val) 2 * jY (i.map Fin.val) (k.map Fin.val) 2 +
          jY (i.map Fin.val) (k.map Fin.val) 3 * jY (i.map Fin.val) (k.map Fin.val) 3)) +
        Jet.smul (-om2 a.val b.val / 4) (jY (i.map Fin.val) (k.map Fin.val) 0 * jY (i.map Fin.val) (k.map Fin.val) 0 +
        jY (i.map Fin.val) (k.map Fin.val) 1 * jY (i.map Fin.val) (k.map Fin.val) 1 +
        jY (i.map Fin.val) (k.map Fin.val) 2 * jY (i.map Fin.val) (k.map Fin.val) 2 +
        jY (i.map Fin.val) (k.map Fin.val) 3 * jY (i.map Fin.val) (k.map Fin.val) 3)⟩ : ZV) n) := by
  match n with
  | 0 => exact JetOf.zero hx
  | 1 => exact JetOf.const hx _
  | 2 => exact (JetOf.smul hx _ (jet_q χ R i k hx)).add hx (JetOf.smul hx _ (jet_r χ R i k hx))
  | n + 3 => exact JetOf.zero hx

end

theorem jet_Gh (hχ : ContDiff ℝ ∞ χ) (hx : x ∈ U0) (a b : Fin 4) (n : ℕ) :
    JetOf (envOf χ R x) x (optDir i) (optDir k) (GhF χ R a b n)
      (zvC ((lines (i.map Fin.val) (k.map Fin.val)).Gchi a.val b.val) n) := by
  have Y := fun a : Fin 4 => jet_Y χ R i k hx a
  match n with
  | 0 => exact JetOf.zero hx
  | 1 =>
    exact (jet_K R i k hχ hx).mul hx (((Y a).mul hx (jet_perp χ R i k hx b)).add hx
      (JetOf.smul hx (-1) ((jet_perp χ R i k hx a).mul hx (Y b))))
  | 2 => exact JetOf.smul hx _ ((((jet_K R i k hχ hx).mul hx (jet_r χ R i k hx)).mul hx (Y a)).mul hx (Y b))
  | n + 3 => exact JetOf.zero hx

theorem jet_Gx (hχ : ContDiff ℝ ∞ χ) (hx : x ∈ U0) (a b : Fin 4) (n : ℕ) :
    JetOf (envOf χ R x) x (optDir i) (optDir k) (GxF χ R x a b n)
      (zvC ((lines (i.map Fin.val) (k.map Fin.val)).Gx a.val b.val) n) := by
  have h := fun n => (jet_Gh R i k hχ hx a b n).add hx
    (JetOf.smul hx (-1) ((jet_E0 R i k hχ hx).mul hx (jet_Gd χ R i k hx a b n)))
  match n with
  | 0 => exact h 0
  | 1 => exact h 1
  | 2 => exact h 2
  | n + 3 =>
    refine (JetOf.zero hx).congr hx fun y _ => ?_
    simp [GxF, GhF, GdF]

end YMFlow.M3.Proofs.TablePoint
