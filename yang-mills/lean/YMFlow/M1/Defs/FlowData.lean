module

public import YMFlow.M1.Defs.GaussStep
public import YMFlow.Defs.Construction
public import YMFlow.Defs.Scales
public import YMFlow.Defs.Symmetry

/-!
# Flows with their fixed choices, and the objects of each level

the working note for M1, Definition 1.4 (the flow and the choices "fixed once", note:143), the paragraph after
Statement 2.16 (`W̃_m`, `E_m`, `S_m`, `τ_m`, `K̃_m`, note:448), Statement 2.17 (`Ē_m`, `S̄_m`), and the
levels of Statement 3.1 (display (levels), note:543).

The note fixes, for every flow `(n, L', β)`, one sequence `(β_m)` given by Axiom a.step and, for every
defined level `m ≥ 1`, one energy and one admissible decomposition (note:143). A definition cannot
name such a choice without `Classical.choose`; instead the structure `Flow K` contains the choices, and
the statements quantify over all flows. `Flow.exists_flow` proves that for every `(n, L', β)` with
`(n, L', β)` of Axiom a.step such a flow exists (from the fields `step` and `wilson` of the construction).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

theorem Construction.b_pos (K : Construction N ε) : 0 < K.b := by
  have := K.three_le_b
  omega

/-- A flow `(n, L', β)` of the construction (note, Definition 1.4) together with the choices fixed once
for it: the sequence `(β_m)` of Axiom a.step with `β_0 = β`, for every level `m + 1` at which
`U_{m+1}` is defined an energy `H_{m+1}` of its law and an admissible decomposition with coefficient
`β_{m+1}`, and admissible data for Wilson's energy at the level `0` with `E = 0` and torus sum of `W`
equal to Wilson's action (Definition 1.4(c)). -/
structure Flow (K : Construction N ε) where
  /-- The number of steps. -/
  n : ℕ
  one_le_n : 1 ≤ n
  /-- `L = bⁿ L'`. -/
  L' : ℕ+
  dvd_L' : K.L₀ ∣ (L' : ℕ)
  /-- The coefficients `β_m`, with `β_0 = β`. -/
  βs : ℕ → ℝ
  lo : hseq N K.b K.βstar n 0 / 2 ≤ βs 0
  hi : βs 0 ≤ 2 * hseq N K.b K.βstar n 0
  /-- The energy `H_{m+1}` chosen for the level `m + 1`. -/
  H : ∀ m, Defined N K.b K.βstar n βs (m + 1) →
    Field (Torus (sideAt K.b K.b_pos n L' (m + 1))) (SU N) → ℝ
  energy : ∀ m (hm : Defined N K.b K.βstar n βs (m + 1)),
    IsEnergy (flowLaw K.b K.b_pos K.βstar K.Q K.Q_meas n L' βs (m + 1) hm) (H m hm)
  /-- The admissible decomposition chosen for the level `m + 1`. -/
  data : ∀ m (hm : Defined N K.b K.βstar n βs (m + 1)),
    AdmissibleData N K.c K.C K.Cj (sideAt K.b K.b_pos n L' (m + 1)) (βs (m + 1)) (H m hm)
  rough : ∀ m, Defined N K.b K.βstar n βs (m + 1) →
    |βs (m + 1) - βs m + kappa N * Real.log K.b| ≤ ε * kappa N * Real.log K.b
  /-- The data of Definition 1.4(c) for Wilson's energy at the level `0`. -/
  data0 : AdmissibleData N K.c K.C K.Cj (sideAt K.b K.b_pos n L' 0) (βs 0)
    (wilsonEnergy (sideAt K.b K.b_pos n L' 0) (βs 0))
  data0_E : ∀ X, data0.E X = 0
  data0_W : ∀ U : Field (Torus (sideAt K.b K.b_pos n L' 0)) (SU N), data0.W.onTorus U = wilsonAction U

/-- For every `(n, L', β)` as in Axiom a.step there is a flow with these parameters: the choices exist
by the fields `step` and `wilson` of the construction. The bound `β ≥ 3` needed for Wilson's data
follows from the admissible data of the level `1` (`3 ≤ β_1`) and the drift bound (e.rough), as in
Statement 2.4 of the note. -/
theorem Flow.exists_flow (K : Construction N ε) (n : ℕ) (hn : 1 ≤ n) (L' : ℕ+) (hL : K.L₀ ∣ (L' : ℕ))
    (β : ℝ) (lo : hseq N K.b K.βstar n 0 / 2 ≤ β) (hi : β ≤ 2 * hseq N K.b K.βstar n 0) :
    ∃ F : Flow K, F.n = n ∧ F.L' = L' ∧ F.βs 0 = β := by
  classical
  obtain ⟨βs, h0, hs⟩ := K.step n hn L' hL β lo hi
  have hdef1 : Defined N K.b K.βstar n βs 1 := by
    refine ⟨hn, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    simpa [hk0, h0] using And.intro lo hi
  have h3 : 3 ≤ β := by
    obtain ⟨H, _, ⟨d⟩⟩ := (hs 0 hdef1).1
    have hb : (1 : ℝ) < K.b := by exact_mod_cast (show 1 < K.b by have := K.three_le_b; omega)
    have hk : 0 ≤ kappa N * Real.log K.b :=
      mul_nonneg (by unfold kappa; positivity) (Real.log_pos hb).le
    have hdrift := (le_abs_self (βs 1 - βs 0 + kappa N * Real.log K.b)).trans (hs 0 hdef1).2
    have hdrop := mul_le_mul_of_nonneg_right K.ε_le hk
    have hnext := d.three_le
    linarith
  obtain ⟨d, hE, hW⟩ := K.wilson (sideAt K.b K.b_pos n L' 0) (βs 0) (h0 ▸ h3)
  refine ⟨
    { n := n
      one_le_n := hn
      L' := L'
      dvd_L' := hL
      βs := βs
      lo := h0 ▸ lo
      hi := h0 ▸ hi
      H := fun m hm => Classical.choose (hs m hm).1
      energy := fun m hm => (Classical.choose_spec (hs m hm).1).1
      data := fun m hm => Classical.choice (Classical.choose_spec (hs m hm).1).2
      rough := fun m hm => (hs m hm).2
      data0 := d
      data0_E := hE
      data0_W := hW }, rfl, rfl, h0⟩

namespace Flow

variable {K : Construction N ε} (F : Flow K)

/-- `U_m` is defined (note, Definition 1.4). -/
abbrev Def (m : ℕ) : Prop := Defined N K.b K.βstar F.n F.βs m

/-- The side `L/ℓ_m` of the torus `Λ_m`. -/
abbrev side (m : ℕ) : ℕ+ := sideAt K.b K.b_pos F.n F.L' m

/-- The law of `U_m`. -/
abbrev law (m : ℕ) (hm : F.Def m) : MeasureTheory.Measure (Field (Torus (F.side m)) (SU N)) :=
  flowLaw K.b K.b_pos K.βstar K.Q K.Q_meas F.n F.L' F.βs m hm

/-- The energy `H_m` fixed for the level `m`; `H_0` is Wilson's energy (note:143). -/
def energyAt : (m : ℕ) → F.Def m → Field (Torus (F.side m)) (SU N) → ℝ
  | 0, _ => wilsonEnergy _ (F.βs 0)
  | m + 1, hm => F.H m hm

/-- The admissible data fixed for the level `m` (for `m = 0` those of Definition 1.4(c)). -/
def adm : (m : ℕ) → (hm : F.Def m) →
    AdmissibleData N K.c K.C K.Cj (F.side m) (F.βs m) (F.energyAt m hm)
  | 0, _ => F.data0
  | m + 1, hm => F.data m hm

/-- The fine side is `b` times the coarse side when `U_{m+1}` is defined. -/
theorem side_succ {m : ℕ} (hm1 : F.Def (m + 1)) : (F.side m : ℕ) = K.b * F.side (m + 1) :=
  sideAt_succ K.b K.b_pos F.L' hm1.lt

/-- `τ_m` (note:448). -/
def tau (m : ℕ) (hm : F.Def m) : ℝ := (F.adm m hm).τ

/-- The torus sum of `W̃_m` (note:448): centering the terms (`a_X - a_X(1)`) subtracts `W(1)`, and the
average over the point symmetries does not change the torus sum (proof of Statement 2.16). For `m = 0`
it is Wilson's action, the torus sum of the canonical family. -/
def Wt (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N)) : ℝ :=
  (F.adm m hm).W.onTorus U - (F.adm m hm).W.onTorus (1 : Field (Torus (F.side m)) (SU N))

/-- `E_m(U) = Σ_X E_X(U)` (note:448). -/
def Em (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N)) : ℝ := ∑ X, (F.adm m hm).E X U

/-- `S_m = β_m W̃_m + E_m` (note:448). -/
def S (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N)) : ℝ :=
  F.βs m * F.Wt m hm U + F.Em m hm U

theorem Em_zero (h : F.Def 0) (U : Field (Torus (F.side 0)) (SU N)) : F.Em 0 h U = 0 := by
  simp [Em, adm, F.data0_E]

end Flow

/-! ## The point symmetries and the kernel `K̃_m` -/

/-- The symmetries of `ℤ⁴` which fix the origin: a permutation of the coordinates and a choice of
reflections (note, Statement 2.16(b)). -/
abbrev PointSym : Type := Equiv.Perm Dir × (Dir → Bool)

theorem card_pointSym : Fintype.card PointSym = 384 := by
  simp only [PointSym, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rfl

/-- The symmetry `x ↦ σx` of the Core (shift zero). -/
def PointSym.toSym {R : Type} [CommRing R] (σ : PointSym) : Sym R := ⟨σ.1, σ.2, 0⟩

/-- The sign `+1` or `-1` with which a symmetry maps a link (`-1` if it reverses it). -/
def Sym.linkSign {R : Type} [CommRing R] (Θ : Sym R) (e : Link R) : ℝ :=
  if (Θ.applyLink e).2 then 1 else -1

/-- The pulled kernel `K^σ(e,e') = s_e s_{e'} K(σe, σe')`, with the signs of `Sym.applyLink`. It is the
kernel of the form `A ↦ ⟨A^{σ⁻¹}, K A^{σ⁻¹}⟩` (the pull by the **inverse** symmetry;
`pullFormKernel σ` in `Defs/Family.lean` is the kernel of `A ↦ ⟨A^σ, K A^σ⟩`). Inversion is a
bijection of the 384 point symmetries, so the average `Kern.pointAvg` is the average of the forms
`A ↦ D²W⁰(1)[A^σ,A^σ]` of the proof of Statement 2.16. -/
def Kern.pull (σ : PointSym) (K : Kern) : Kern := fun e e' =>
  (σ.toSym : Sym ℤ).linkSign e * (σ.toSym : Sym ℤ).linkSign e' *
    K ((σ.toSym : Sym ℤ).applyLink e).1 ((σ.toSym : Sym ℤ).applyLink e').1

/-- The average over the 384 point symmetries. -/
def Kern.pointAvg (K : Kern) : Kern := fun e e' =>
  (Fintype.card PointSym : ℝ)⁻¹ * ∑ σ : PointSym, Kern.pull σ K e e'

/-- A kernel invariant under every point symmetry is its own average. -/
theorem Kern.pointAvg_eq (K : Kern) (h : ∀ σ, Kern.pull σ K = K) : K.pointAvg = K := by
  funext e e'
  simp only [Kern.pointAvg, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card PointSym : ℝ) ≠ 0 := by rw [card_pointSym]; norm_num
  field_simp

namespace Flow

variable {K : Construction N ε} (F : Flow K)

/-- `K̃_m = D²W̃_m(1)` (note:448): `K̃_0 = K_0 = curl*curl` (Statement 2.16(c)); for `m ≥ 1` the average
over the point symmetries of the scalar kernel of the second derivative of the chosen `W` (centering
does not change it). -/
def Kt : (m : ℕ) → F.Def m → Kern
  | 0, _ => curlKern
  | m + 1, hm => Kern.pointAvg (F.data m hm).W.kernel

/-! ## The truncated function `S̄_m` (Statement 2.17) -/

/-- A set `X` of links of `Λ_m` is retained if `diam X ≤ (log α)^5` and `diam X ≤ L_m/10`
(note, Statement 2.17), `α = β_m`. -/
def Retained (m : ℕ) (X : Finset (Link (Torus (F.side m)))) : Prop :=
  (sdiam X : ℝ) ≤ Real.log (F.βs m) ^ 5 ∧ 10 * sdiam X ≤ (F.side m : ℕ)

instance (m : ℕ) : DecidablePred (F.Retained m) := fun X => by
  unfold Retained
  infer_instance

/-- `Ē_m(U) = (384 L_m⁴)⁻¹ Σ_{(t,σ)} Σ_{X retained} E_X(θ_t(U^σ))` (note, Statement 2.17). -/
def Ebar (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N)) : ℝ :=
  ((Fintype.card PointSym : ℝ) * ((F.side m : ℕ) : ℝ) ^ 4)⁻¹ *
    ∑ t : Pt (Torus (F.side m)), ∑ σ : PointSym,
      ∑ X ∈ Finset.univ.filter (F.Retained m),
        (F.adm m hm).E X (translate t ((σ.toSym : Sym (Torus (F.side m))).pull U))

/-- `S̄_m = β_m W̃_m + Ē_m` (note, Statement 2.17). -/
def Sbar (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N)) : ℝ :=
  F.βs m * F.Wt m hm U + F.Ebar m hm U

/-- At the level `0`, `E = 0`, so `Ē_0 = 0` and `S̄_0 = S_0`. -/
theorem Ebar_zero (h : F.Def 0) (U : Field (Torus (F.side 0)) (SU N)) : F.Ebar 0 h U = 0 := by
  simp [Ebar, adm, F.data0_E]

theorem Sbar_zero (h : F.Def 0) (U : Field (Torus (F.side 0)) (SU N)) : F.Sbar 0 h U = F.S 0 h U := by
  simp [Sbar, S, Ebar_zero, Em_zero]

end Flow

/-! ## The levels (display (levels) before Statement 3.1) -/

/-- `M = ⌊(1 - 3ε) n⌋` with `n = ⌊(β - β_*)/κ_b⌋₊`. -/
def Construction.levelM (K : Construction N ε) (β : ℝ) : ℕ := ⌊(1 - 3 * ε) * (K.stepsM1 β : ℝ)⌋₊

/-- `i_* = ⌈c_*⁻¹ log β⌉`. -/
def levelIstar (cstar β : ℝ) : ℕ := ⌈cstar⁻¹ * Real.log β⌉₊

/-- The flow `(n, L/bⁿ, β)` of Statement 3.1: its parameters are those of `β` and of a multiple `L`
of `L₂`. -/
def Flow.IsLevelFlow {K : Construction N ε} (F : Flow K) (β : ℝ) (L : ℕ+) : Prop :=
  F.n = K.stepsM1 β ∧ (F.L' : ℕ) * K.b ^ F.n = (L : ℕ) ∧ F.βs 0 = β

/-- The conclusions (i)-(v) of Statement 3.1 for a threshold `β̄₁ ≥ β_*` (used in Sections 8 and 9 as
standing hypotheses; Statement 3.1 says that for every `c_* ∈ (0,1]` some `β̄₁` has them): for
`β ≥ β̄₁`, (i) `n ≥ 1` and `h_0/2 ≤ β ≤ 2h_0`; (iii) `n - m ≥ εn` for `m ≤ M + i_*`, `n - M ≥ 3εn`,
`b^{εn} ≥ exp(εβ/(2κ))`; (iv) `log ℓ_M ≥ (1-3ε)β/κ - C₁` with `C₁ = β_*/κ + 2 log b`; and for every
multiple `L` of `L₂` and the flow `(n, L/bⁿ, β)`: (ii) `U_m` is defined for `m ≤ M + i_* + 1`,
`εβ ≤ β_m ≤ β` for `m ≤ M + i_*`, `β_M/2 ≤ β_{M+i} ≤ β_M` for `i ≤ i_*`; (v) every side `L/ℓ_m`,
`m ≤ M + i_*`, is a multiple of `4`. -/
def LevelsHold (K : Construction N ε) (cstar βbar1 : ℝ) : Prop :=
  K.βstar ≤ βbar1 ∧
  ∀ β ≥ βbar1, 1 ≤ K.stepsM1 β ∧
    hseq N K.b K.βstar (K.stepsM1 β) 0 / 2 ≤ β ∧ β ≤ 2 * hseq N K.b K.βstar (K.stepsM1 β) 0 ∧
    (∀ m ≤ K.levelM β + levelIstar cstar β, ε * K.stepsM1 β ≤ (K.stepsM1 β : ℝ) - m) ∧
    3 * ε * K.stepsM1 β ≤ (K.stepsM1 β : ℝ) - K.levelM β ∧
    Real.exp (ε * β / (2 * kappa N)) ≤ (K.b : ℝ) ^ (ε * K.stepsM1 β) ∧
    (1 - 3 * ε) * β / kappa N - (K.βstar / kappa N + 2 * Real.log K.b) ≤
      Real.log ((K.b : ℝ) ^ K.levelM β) ∧
    ∀ (L : ℕ+), (K.sideM1 β : ℕ) ∣ (L : ℕ) → ∀ F : Flow K, F.IsLevelFlow β L →
      (∀ m ≤ K.levelM β + levelIstar cstar β + 1, F.Def m) ∧
      (∀ m ≤ K.levelM β + levelIstar cstar β, ε * β ≤ F.βs m ∧ F.βs m ≤ β) ∧
      (∀ i ≤ levelIstar cstar β, F.βs (K.levelM β) / 2 ≤ F.βs (K.levelM β + i) ∧
        F.βs (K.levelM β + i) ≤ F.βs (K.levelM β)) ∧
      ∀ m ≤ K.levelM β + levelIstar cstar β, 4 ∣ (F.side m : ℕ)

end YMFlow
