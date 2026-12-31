module

public import SigmaModel.Defs.Obs.Class
public import SigmaModel.Defs.Obs.Law

/-!
# The difference of two energies and the marks (paper, L1204-L1245)

`EnergyData` holds what (e.obs.energy) needs: arbitrary matrices on arbitrary finite index sets, 0-1
masks, and three vector fields. The identity is linear algebra and holds for all of them, so
truncation and folding cost nothing. `energyData` fills in the kernels of a step and the spins. With
`clip = false` it is the extension of L1257: no clipping, output masks one, quadratic output energy.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- The data of (e.obs.energy): `𝔅` fine bonds, `𝔅'` coarse bonds, `𝔜` blocks, `ℌ` outputs of `𝖭`.
-/
structure EnergyData (𝔅 𝔅' 𝔜 ℌ : Type) (n : ℕ) where
  /-- `c_0` -/
  c₀ : ℝ
  /-- `d_*` -/
  d : ℝ
  /-- `u` -/
  u : ℝ
  /-- `u'` -/
  u' : ℝ
  /-- `𝖤_i^s` -/
  root : 𝔅 → 𝔅 → ℝ
  /-- `𝖤_{i+1}^s` -/
  root' : 𝔅' → 𝔅' → ℝ
  /-- `𝖬_s` -/
  isoM : (Fin 2 × 𝔅) ⊕ 𝔜 → Fin 2 × 𝔅' → ℝ
  /-- `𝖭_s` -/
  isoN : ℌ → Fin 2 × 𝔅' → ℝ
  /-- the input masks -/
  mask : 𝔅 → ℝ
  /-- the output masks -/
  mask' : 𝔅' → ℝ
  /-- whether the output gradient is clipped -/
  clip : Bool
  /-- `∇q` -/
  grad : 𝔅 → Amb n
  /-- `∇'V` -/
  grad' : 𝔅' → Amb n
  /-- `η` -/
  obs : 𝔜 → Amb n

namespace EnergyData

variable {𝔅 𝔅' 𝔜 ℌ : Type} [Fintype 𝔅] [Fintype 𝔅'] [Fintype 𝔜] [Fintype ℌ] {n : ℕ}
    (D : EnergyData 𝔅 𝔅' 𝔜 ℌ n)

/-- `X = 𝖣_i^s q` -/
noncomputable def X (r : Fin 2 × 𝔅) : Amb n := if r.1 = 0 then √D.c₀ • D.grad r.2 else ∑ f,
    D.root r.2 f • D.grad f

/-- `X' = 𝖣_{i+1}^s V` -/
noncomputable def X' (r : Fin 2 × 𝔅') : Amb n :=
  if r.1 = 0 then √D.c₀ • D.grad' r.2 else ∑ f, D.root' r.2 f • D.grad' f

/-- the output bond is long and the output gradient is clipped there -/
def Long (f : 𝔅') : Prop := D.clip = true ∧ D.u' < ‖D.grad' f‖

open Classical in
/-- `ζ = (√c₀ clip ∇'V, a' X'_2)` (L1210) -/
noncomputable def ζ (r : Fin 2 × 𝔅') : Amb n :=
  if r.1 = 0 then √D.c₀ • (if D.Long r.2 then (D.u' / ‖D.grad' r.2‖) • D.grad' r.2 else D.grad' r.2)
  else D.mask' r.2 • D.X' r

/-- `(z, w) = 𝖬_s ζ` -/
noncomputable def zw (ρ : (Fin 2 × 𝔅) ⊕ 𝔜) : Amb n := ∑ s, D.isoM ρ s • D.ζ s

/-- `𝖭_s ζ` -/
noncomputable def Nζ (h : ℌ) : Amb n := ∑ s, D.isoN h s • D.ζ s

/-- `F_e` (L1217) -/
noncomputable def F (e : 𝔅) : ℝ :=
  surrogate D.c₀ D.d D.u ‖D.grad e‖ + D.mask e * (‖D.X (1, e)‖ ^ 2 / 2) -
    ∑ i, inner ℝ (D.zw (Sum.inl (i, e))) (D.X (i, e)) + (∑ i, ‖D.zw (Sum.inl (i, e))‖ ^ 2) / 2

/-- `B_Y` (L1217) -/
noncomputable def B (Y : 𝔜) : ℝ := ‖D.obs Y - D.zw (Sum.inr Y)‖ ^ 2 / 2

open Classical in
/-- `C_f` (L1218) -/
noncomputable def C (f : 𝔅') : ℝ :=
  if D.Long f then (D.c₀ - D.d) * D.u' * ‖D.grad' f‖ - D.c₀ * D.u' ^ 2 / 2 else 0

/-- `N_h` (L1218) -/
noncomputable def N (h : ℌ) : ℝ := ‖D.Nζ h‖ ^ 2 / 2

/-- `U_f` (L1219) -/
noncomputable def U (f : 𝔅') : ℝ :=
  ∑ i, inner ℝ (D.ζ (i, f)) (∑ ρ, D.isoM (Sum.inl ρ) (i, f) • D.X ρ + ∑ Y, D.isoM (Sum.inr Y)
      (i, f) • D.obs Y - D.X' (i, f))

/-- `Z_f` (L1220) -/
noncomputable def Z (f : 𝔅') : ℝ :=
  (∑ i, inner ℝ (D.ζ (i, f)) (D.ζ (i, f) - ∑ ρ, D.isoM ρ (i, f) • D.zw ρ - ∑ h,
      D.isoN h (i, f) • D.Nζ h)) / 2

/-- The input energy `E_{i,u}^s(q)`. -/
noncomputable def input : ℝ := ∑ e, (surrogate D.c₀ D.d D.u ‖D.grad e‖ +
    D.mask e * (‖D.X (1, e)‖ ^ 2 / 2))

/-- The output energy `E_{i+1,u'}^s(V)`; quadratic if there is no clipping. -/
noncomputable def output : ℝ :=
  ∑ f, ((if D.clip then surrogate D.c₀ D.d D.u' ‖D.grad' f‖ else D.c₀ * ‖D.grad' f‖ ^ 2 / 2) +
    D.mask' f * (‖D.X' (1, f)‖ ^ 2 / 2))

end EnergyData

/-! ### The data of a step -/

section Step

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The data of a step with the kernels `O` on the tori `T, T'`, for spins `q, V` and directions
`m̂`. -/
noncomputable def energyData (O : StepOps G G') (T : Periods G) (T' : Periods G') (c₀ d R u u' : ℝ)
    (clip : Bool)
    (q : Config G n) (V : Config G' n) (mhat : G' → Amb n) :
    EnergyData (EdgeOf G) (EdgeOf G') G' (RowOf G' ⊕ G') n where
  c₀ := c₀
  d := d
  u := u
  u' := u'
  root := O.root
  root' := O.root'
  isoM := O.isoM
  isoN := O.isoN
  mask := T.mask R u q
  mask' := if clip then T'.mask R u' V else fun _ => 1
  clip := clip
  grad := T.diff q
  grad' := T'.diff V
  obs Y := V Y - mhat Y

/-- The truncation index: `𝖤, 𝖬, 𝖭` are cut at `⌊r/10⌋` for `r = ⌊M/10⁵⌋` (L1206-L1207). -/
def cutRange (M : ℕ) : ℕ := M / 10 ^ 5 / 10

/-- A mark: a fine bond, a block or a coarse bond (L1226-L1229). -/
abbrev Mark (G G' : Type) : Type := EdgeOf G ⊕ G' ⊕ EdgeOf G'

/-- The site of the fine torus from which distances to a block are measured. -/
def Periods.blockBase (g : StepGrid) (T : Periods G) (T' : Periods G') (Y : G') : G :=
    T.siteOf g T' Y 0

/-- The site from which distances to a mark are measured. -/
def markSite (g : StepGrid) (T : Periods G) (T' : Periods G') : Mark G G' → G
  | Sum.inl e => e.1
  | Sum.inr (Sum.inl Y) => T.blockBase g T' Y
  | Sum.inr (Sum.inr f) => T.blockBase g T' f.1

/-- `x` is within distance `ρ` of the marks `m`, in fine units (L1229-L1236). The radii are `3M` for
fixed spins, `5M/2` for the terms which are not selected, `5M` for assigned terms, `8M` for assigned
squares, `14M` for assigned profiles. -/
def NearMarks (g : StepGrid) (T : Periods G) (T' : Periods G') (m : Finset (Mark G G')) (ρ : ℝ)
    (x : G) : Prop :=
  ∃ a ∈ m, T.dist x (markSite g T T' a) ≤ ρ

/-- **The supports of the assigned profiles and tests** (L1226-L1236, L1257): `m` are the marks of
one component. Within `14 M` of `m` the marked bonds and blocks lie in the closed support of `1 -
G`, and the unmarked ones in the closed support of `G`; the output bonds near `m` are marked if and
only if they are long. In the extension (`clip = false`) there is no output mark and the output
chords near `m` are at most `4u'`. -/
structure IsMarking (g : StepGrid) (T : Periods G) (T' : Periods G') (M : ℕ) (W u u' : ℝ)
    (clip : Bool) (q : Config G n)
    (V : Config G' n) (mhat : G' → Amb n) (m : Finset (Mark G G')) : Prop where
  /-- marked fine bonds -/
  fine : ∀ e, Sum.inl e ∈ m → u / 4 ≤ ‖T.diff q e‖
  /-- unmarked fine bonds -/
  fine' : ∀ e, Sum.inl e ∉ m → NearMarks g T T' m (14 * M) e.1 → ‖T.diff q e‖ ≤ u / 2
  /-- marked blocks -/
  block : ∀ Y, Sum.inr (Sum.inl Y) ∈ m → W * u ≤ ‖(V Y : Amb n) - mhat Y‖
  /-- unmarked blocks -/
  block' : ∀ Y, Sum.inr (Sum.inl Y) ∉ m → NearMarks g T T' m (14 * M) (T.blockBase g T' Y) →
    ‖(V Y : Amb n) - mhat Y‖ ≤ 2 * W * u
  /-- output bonds -/
  output : ∀ f, NearMarks g T T' m (14 * M) (T.blockBase g T' f.1) →
    if clip then (Sum.inr (Sum.inr f) ∈ m ↔ u' < ‖T'.diff V f‖) else ‖T'.diff V f‖ ≤ 4 * u'
  /-- no output marks in the extension -/
  noOutput : clip = false → ∀ f, Sum.inr (Sum.inr f) ∉ m

open Classical in
/-- The sum `S` of the assigned terms which are not selected (L1237, L1253): `F_e, B_Y` within
`5M/2` of the marks and all other terms within `5M`. -/
noncomputable def assignedEnergy [Fintype G] [Fintype G'] (D : EnergyData (EdgeOf G)
    (EdgeOf G') G' (RowOf G' ⊕ G') n)
    (g : StepGrid) (T : Periods G) (T' : Periods G') (M : ℕ) (m : Finset (Mark G G')) : ℝ :=
  (∑ e : EdgeOf G, if NearMarks g T T' m (5 * M / 2) e.1 then D.F e else 0) +
    (∑ Y : G', if NearMarks g T T' m (5 * M / 2) (T.blockBase g T' Y) then D.B Y else 0) +
    (∑ f : EdgeOf G', if NearMarks g T T' m (5 * M) (T.blockBase g T' f.1) then D.C f + D.U f +
        D.Z f else 0) +
    ∑ h : RowOf G' ⊕ G', if NearMarks g T T' m (5 * M) (T.blockBase g T' (Sum.elim rowSite id h))
        then D.N h else 0

end Step

end SigmaModel
