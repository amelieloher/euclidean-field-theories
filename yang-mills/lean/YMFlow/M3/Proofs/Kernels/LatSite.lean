module

public import YMFlow.M3.Proofs.Kernels.LatConv
public import YMFlow.M3.Proofs.Kernels.Frames

/-!
# l.kernels, helper: sites as cells and types

Links and points are `Pt ℤ × T` with the types `T = Dir`, `T = Unit` and the positions `x + o(τ)`. Sums over the middle
site of a product are sums over the types and the cells; the displacements of a pair of types form the coset
`ℤ⁴ + o(τ) - o(τ')`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Complex

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ}

/-- Sites with cells, types and offsets. -/
structure LatSite (S T : Type) where
  site : Pt ℤ → T → S
  cell : S → Pt ℤ
  ty : S → T
  off : T → Dir → ℝ
  site_cell : ∀ s, site (cell s) (ty s) = s
  cell_site : ∀ z τ, cell (site z τ) = z
  ty_site : ∀ z τ, ty (site z τ) = τ

variable {S S' S'' T T' T'' : Type}

/-- The position. -/
def LatSite.pos (L : LatSite S T) (s : S) : Dir → ℝ := ptR (L.cell s) + L.off (L.ty s)

/-- Sites as cells and types. -/
def LatSite.equiv (L : LatSite S T) : S ≃ Pt ℤ × T where
  toFun s := (L.cell s, L.ty s)
  invFun p := L.site p.1 p.2
  left_inv s := L.site_cell s
  right_inv p := by simp [L.cell_site, L.ty_site]

lemma ptR_sub (z z' : Pt ℤ) : ptR (z - z') = ptR z - ptR z' := by
  funext a; simp [ptR]

/-- The displacements `y + o(τ) - o'(τ')`. -/
def uY (L : LatSite S T) (L' : LatSite S' T') (τ : T) (τ' : T') (y : Pt ℤ) : Dir → ℝ :=
  ptR y + L.off τ - L'.off τ'

/-- The coset of the displacements of a pair of types. -/
def coset (L : LatSite S T) (L' : LatSite S' T') (τ : T) (τ' : T') : Set (Dir → ℝ) :=
  {d | ∃ z : Pt ℤ, d = uY L L' τ τ' z}

lemma pos_sub_site (L : LatSite S T) (L' : LatSite S' T') (s : S) (y : Pt ℤ) (τ' : T') :
    L.pos s - L'.pos (L'.site (L.cell s - y) τ') = uY L L' (L.ty s) τ' y := by
  simp only [LatSite.pos, uY, L'.cell_site, L'.ty_site, ptR_sub]
  abel

lemma pos_sub_mem (L : LatSite S T) (L' : LatSite S' T') (s : S) (s' : S') :
    L.pos s - L'.pos s' ∈ coset L L' (L.ty s) (L'.ty s') :=
  ⟨L.cell s - L'.cell s', by simp only [LatSite.pos, uY, ptR_sub]; abel⟩

lemma coset_sub (L : LatSite S T) (L' : LatSite S' T') (L'' : LatSite S'' T'') {τ : T} {τ'' : T''} (τ' : T')
    {d : Dir → ℝ} (hd : d ∈ coset L L'' τ τ'') (y : Pt ℤ) : d - uY L L' τ τ' y ∈ coset L' L'' τ' τ'' := by
  obtain ⟨z, rfl⟩ := hd
  exact ⟨z - y, by simp only [uY, ptR_sub]; abel⟩

/-- A sum over the sites as a sum over the types and the cells `z₀ - y`. -/
lemma tsum_site {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [Fintype T] [DecidableEq T]
    (L : LatSite S T)
    (H : S → E) (hH : ∀ τ, Summable fun y => H (L.site y τ)) (z0 : Pt ℤ) :
    ∑' s, H s = ∑ τ, ∑' y, H (L.site (z0 - y) τ) := by
  rw [← L.equiv.symm.tsum_eq]
  have e1 : ∀ p : Pt ℤ × T, H (L.equiv.symm p) = H (L.site p.1 p.2) := fun p => rfl
  simp only [e1]
  rw [← (Equiv.prodComm T (Pt ℤ)).tsum_eq]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  have hsum : Summable fun p : T × Pt ℤ => H (L.site p.2 p.1) := by
    have : (fun p : T × Pt ℤ => H (L.site p.2 p.1)) = fun p => ∑ τ, if p.1 = τ then H (L.site p.2 τ) else 0 := by
      funext p; simp
    rw [this]
    refine summable_sum fun τ _ => ?_
    have hinj : Function.Injective fun y : Pt ℤ => (τ, y) := fun y y' h => by simpa using h
    have h2 := (summable_extend_zero (f := fun y => H (L.site y τ)) hinj).2 (hH τ)
    refine h2.congr fun p => ?_
    obtain ⟨τ0, y⟩ := p
    by_cases h : τ0 = τ
    · subst h
      rw [hinj.extend_apply]
      simp
    · rw [Function.extend_apply']
      · simp [h]
      · rintro ⟨y', hy'⟩
        exact h (congrArg Prod.fst hy').symm
  rw [hsum.tsum_prod' fun τ => hH τ, tsum_fintype]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← (Equiv.subLeft z0).tsum_eq]
  rfl

/-- Translation invariance of a kernel. -/
def TIK (L : LatSite S T) (L' : LatSite S' T') (f : S → S' → LieEnd N) : Prop :=
  ∀ s s', f s s' = f (L.site 0 (L.ty s)) (L'.site (L'.cell s' - L.cell s) (L'.ty s'))

/-- The coefficients of a translation invariant kernel at the displacements `uY`. -/
def cKer (L : LatSite S T) (L' : LatSite S' T') (f : S → S' → LieEnd N) (τ : T) (τ' : T') (γ δ : LieIdx N)
    (y : Pt ℤ) : ℂ :=
  ((f (L.site 0 τ) (L'.site (-y) τ') γ δ : ℝ) : ℂ)

lemma TIK.apply_site {L : LatSite S T} {L' : LatSite S' T'} {f : S → S' → LieEnd N} (hf : TIK L L' f) (s : S)
    (y : Pt ℤ) (τ' : T') (γ δ : LieIdx N) :
    ((f s (L'.site (L.cell s - y) τ') γ δ : ℝ) : ℂ) = cKer L L' f (L.ty s) τ' γ δ y := by
  rw [hf, L'.cell_site, L'.ty_site, cKer]
  congr 5
  abel

/-- The moments of a translation invariant kernel. -/
def MomK (L : LatSite S T) (L' : LatSite S' T') (f : S → S' → LieEnd N) : Prop :=
  ∀ τ τ' γ δ, Mom (cKer L L' f τ τ' γ δ) (uY L L' τ τ')

end YMFlow.M3.Proofs.Kernels
