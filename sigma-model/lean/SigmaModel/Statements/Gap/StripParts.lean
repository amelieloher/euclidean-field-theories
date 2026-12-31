module

public import SigmaModel.Statements.Gap.Trials
public import SigmaModel.Statements.Gap.Cuts

/-!
# u.gap.strip: straight strips with corners, P2:L5843–5896
One interface for the four cuts, the two rings with averaged radii, the two rings of the rare
events and the rings with growing pieces. The geometry is in GapCutFamily, GapRingSystem and
GapRingFamily, the entropy in GapStripDensity and GapStripEntropy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Gap

/-- Straight strips R of width b, and corners V. The box of a strip extends it by K sites on
each long side, its outer strips by K further sites. O holds the prescribed sites. P2:L5847–5851. -/
structure Gap.StripSystem {w : ℕ} (O : Finset (Site w w)) (K b : ℕ) {M : ℕ}
    (R : Fin M → Rectangle w) (axis : Fin M → Bool) (V : Finset (Site w w)) : Prop where
  valid : ∀ σ, (R σ).valid ∧ (R σ).axisLength (axis σ) = b ∧ b+4*K ≤ w
  corner : ∀ σ, Disjoint V ((R σ).normalBox (axis σ) (2*K)).sites
  apart : ∀ σ τ, σ ≠ τ →
    Disjoint ((R σ).normalBox (axis σ) (2*K)).sites ((R τ).normalBox (axis τ) (2*K)).sites
  free : Disjoint O (V ∪ Finset.univ.biUnion fun σ => ((R σ).normalBox (axis σ) K).sites)

/-- All sites of a strip system. -/
def Gap.stripSites {w M : ℕ} (R : Fin M → Rectangle w) (V : Finset (Site w w)) :
    Finset (Site w w) :=
  V ∪ Finset.univ.biUnion fun σ => (R σ).sites

/-- Tangential interval i of length at most l with offset a < l. Interval 0 starts at the end of
the strip. Beyond the strip the piece is empty. P2:L5851, L5877. -/
def Gap.Rectangle.piece {w : ℕ} (R : Rectangle w) (axis : Bool) (l a i : ℕ) : Rectangle w :=
  R.slice (!axis) (i*l-a) (min ((i+1)*l-a) (R.axisLength (!axis)) - (i*l-a))

/-- The factorised density of a subdivided strip system, P2:L5853–5858, with the numbers of the
geometry. m pieces per strip cover it. -/
def GapStripDensity.Stmt : Prop :=
  ∀ C c : ℝ, 0 < C → 0 < c → ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧
    ∀ (X : Type) [MeasurableSpace X] (v : VertexLaw X), 3 ≤ v.w → v.increments C c →
    ∀ (K b M : ℕ) (R : Fin M → Rectangle v.w) (axis : Fin M → Bool) (V : v.Sites),
      1 ≤ b → b ≤ K → StripSystem ∅ K b R axis V →
      ∀ l a m : ℕ, a < l → (∀ σ, (R σ).axisLength (!axis σ) + a ≤ m*l) →
      let U := Finset.univ \ (V ∪ Finset.univ.biUnion fun σ =>
        ((R σ).normalBox (axis σ) K).sites)
      let Y := fun p : Fin M × Fin m => ((R p.1).piece (axis p.1) l a p.2).sites
      let U₀ := fun p : Fin M × Fin m => ((R p.1).piece (axis p.1) l a p.2).outerStrips
        (axis p.1) K
      (Disjoint V (Finset.univ.biUnion Y) ∧ stripSites R V = V ∪ Finset.univ.biUnion Y ∧
        Disjoint (stripSites R V) U ∧ (∀ p, U₀ p ⊆ U) ∧
        ∀ p p', p ≠ p' → Disjoint (Y p) (Y p')) ∧
      ∀ z : v.Array,
        |Real.log (v.conditionalDensity (stripSites R V) U z /
          (v.density V z * ∏ p, v.conditionalDensity (Y p) (U₀ p) z))| ≤
          C'*((boundary V).card + K*(M*m) +
            Real.exp (-c'*K)*∑ σ, ((R σ).axisLength (!axis σ):ℝ))

/-- A family of strip systems at depths i < T, inside a free set Z of area O(t²). The rows with
which the strips begin are different at different depths, so that a base point of a piece is
used once in the average. P2:L5847–5849, L5877–5880. -/
structure Gap.StripFamily {w : ℕ} [NeZero w] (O : Finset (Site w w)) (K b M Λ t T : ℕ)
    (R : ℕ → Fin M → Rectangle w) (axis : Fin M → Bool) (V : ℕ → Finset (Site w w))
    (Z : Finset (Site w w)) : Prop where
  system : ∀ i < T, StripSystem O K b (R i) axis (V i)
  corner : ∀ i < T, (boundary (V i)).card ≤ Λ*K
  length : ∀ i < T, ∀ σ, (R i σ).axisLength (!axis σ) ≤ Λ*t
  rows : ∀ i < T, ∀ i' < T, i ≠ i' → ∀ σ, Disjoint ((R i σ).slice (axis σ) 0 1).sites
    ((R i' σ).slice (axis σ) 0 1).sites
  free : Disjoint Z O
  area : Z.card ≤ Λ*t^2
  inner : ∀ h, Λ*h ≤ t → ∀ i < T, ∀ σ,
    ∀ x ∈ (((R i σ).slice (axis σ) 0 1).slice (!axis σ) h
      ((R i σ).axisLength (!axis σ)-2*h)).sites, Compact.ball x h ⊆ Z

/-- Averaging over depths and offsets: some depth has relative entropy at most ε t for both
prescribed laws. The trimming K is fixed before the size t. P2:L5869–5895. -/
def GapStripEntropy.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular → F.selected →
    ∀ b Λ : ℕ, 1 ≤ b → 1 ≤ Λ → ∀ ε > (0 : ℝ), ∃ K t₀ : ℕ, b ≤ K ∧
      ∀ j, let v := F j
      ∀ (t T M : ℕ), t₀ ≤ t → t ≤ v.w → t ≤ Λ*T → M ≤ 8 →
      ∀ (P P' : v.Sites) (R : ℕ → Fin M → Rectangle v.w) (axis : Fin M → Bool)
        (V : ℕ → v.Sites) (Z : v.Sites),
        StripFamily (P ∪ P') K b M Λ t T R axis V Z →
        ∀ q q' : v.Array, ∃ i < T,
          entropy (marginal (v.given P q) (stripSites (R i) (V i)))
            (marginal (v.given P' q') (stripSites (R i) (V i))) ≤ ENNReal.ofReal (ε*t)

/-- The four cuts as a strip family without corners, P2:L5845. -/
def GapCutFamily.Stmt : Prop :=
  ∃ Λ : ℕ, 1 ≤ Λ ∧ ∀ b K : ℕ, 1 ≤ b → b ≤ K → ∃ g₀ : ℕ, ∀ w : ℕ, 3 ≤ w → ∀ [NeZero w],
    ∀ g ≥ g₀, ∀ (D : Fin 4 → Rectangle w) (axis : Fin 4 → Bool), cutGeometry D axis g →
    ∀ O : Finset (Site w w), (∀ i, Disjoint O (D i).sites) →
    g ≤ w ∧ ∃ (T : ℕ) (Z : Finset (Site w w)), g ≤ Λ*T ∧ T+b ≤ g+1 ∧
      StripFamily O K b 4 Λ g T (fun i σ => (D σ).slice (axis σ) (g+i) b) axis (fun _ => ∅) Z

/-- Side j of the ring of layers s ≤ d < s+b about D, trimmed by 3K sites at both ends: bottom,
top, left, right. P2:L5849. -/
def Gap.Rectangle.ringSide {w : ℕ} (D : Rectangle w) (s b K : ℕ) (j : Fin 4) : Rectangle w :=
  let near : ZMod w := -((s+b-1 : ℕ) : ZMod w)
  let trim : ZMod w := (3*K : ℕ) - (s : ZMod w)
  ![⟨D.origin+(trim,near), D.width+2*s-6*K, b⟩,
    ⟨D.origin+(trim,((D.height+s-1 : ℕ) : ZMod w)), D.width+2*s-6*K, b⟩,
    ⟨D.origin+(near,trim), b, D.height+2*s-6*K⟩,
    ⟨D.origin+(((D.width+s-1 : ℕ) : ZMod w),trim), b, D.height+2*s-6*K⟩] j

/-- The eight sides of the rings at distances s and t. -/
def Gap.Rectangle.ringStrips {w : ℕ} (D : Rectangle w) (s t b K : ℕ) (σ : Fin 8) : Rectangle w :=
  if h : σ.val < 4 then D.ringSide s b K ⟨σ.val,h⟩
  else D.ringSide t b K ⟨σ.val-4,by omega⟩

/-- Normal coordinates of the eight sides: the second axis for bottom and top. -/
def Gap.ringAxis (σ : Fin 8) : Bool := 2 ≤ σ.val % 4

/-- The trimmed corners of both rings. -/
def Gap.Rectangle.ringCorners {w : ℕ} (D : Rectangle w) (s t b K : ℕ) : Finset (Site w w) :=
  (D.ring s b ∪ D.ring t b) \ Finset.univ.biUnion fun σ => (D.ringStrips s t b K σ).sites

/-- Two rings at distances s < t as eight strips and eight corners, P2:L5847–5849. The first
four strips belong to the inner ring. The strip σ is parallel to one side of D, and its normal
coordinate determines the distance. -/
def GapRingSystem.Stmt : Prop :=
  ∃ Λ : ℕ, 1 ≤ Λ ∧ ∀ w : ℕ, 3 ≤ w → ∀ [NeZero w], ∀ (D : Rectangle w) (r b K s t : ℕ),
    D.valid → D.longest+4*r ≤ w → 1 ≤ b → b ≤ K → 1000*K ≤ r →
    r ≤ 20*s → s+b+r/20 ≤ t → 20*(t+b) ≤ 19*r →
    StripSystem (Finset.univ \ ((D.expand r).sites \ D.sites)) K b
        (D.ringStrips s t b K) ringAxis (D.ringCorners s t b K) ∧
      stripSites (D.ringStrips s t b K) (D.ringCorners s t b K) = D.ring s b ∪ D.ring t b ∧
      (boundary (D.ringCorners s t b K)).card ≤ Λ*K ∧
      ∀ σ, (D.ringStrips s t b K σ).axisLength (!ringAxis σ) ≤ D.longest+2*r

/-- The rings of l.gap.cut as a strip family, P2:L5847–5849, L5866. -/
def GapRingFamily.Stmt : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ Λ : ℕ, 1 ≤ Λ ∧ ∀ b K : ℕ, 1 ≤ b → b ≤ K → ∃ r₀ : ℕ,
    ∀ w : ℕ, 3 ≤ w → ∀ [NeZero w], ∀ r ≥ r₀, ∀ D : Rectangle w, D.valid →
      D.longest+4*r ≤ w → (D.longest : ℝ) ≤ A*r →
      ∀ O : Finset (Site w w), Disjoint O ((D.expand r).sites \ D.sites) →
      ∃ (T s t : ℕ) (Z : Finset (Site w w)), r ≤ Λ*T ∧
        (∀ i < T, 1 ≤ s+i ∧ r ≤ 8*(s+i) ∧ 6*(s+i) ≤ r ∧ 5*r ≤ 6*(t+i) ∧ 8*(t+i) ≤ 7*r ∧
          t+i+b ≤ r ∧ s+i+b ≤ t+i ∧
          stripSites (D.ringStrips (s+i) (t+i) b K) (D.ringCorners (s+i) (t+i) b K) =
            D.ring (s+i) b ∪ D.ring (t+i) b) ∧
        StripFamily O K b 8 Λ r T (fun i => D.ringStrips (s+i) (t+i) b K) ringAxis
          (fun i => D.ringCorners (s+i) (t+i) b K) Z

/-- l.gap.cut for the four cuts. -/
theorem assembleGapCutEntropy (entropy : GapStripEntropy.Stmt) (geom : GapCutFamily.Stmt) :
    GapCutEntropy.Stmt := by
  intro X _ _ F hF hsel b hb ε hε
  obtain ⟨Λ,hΛ,geom⟩ := geom
  obtain ⟨K,t₀,hK,entropy⟩ := entropy X F hF hsel b Λ hb hΛ ε hε
  obtain ⟨g₀,geom⟩ := geom b K hb hK
  obtain ⟨C,c,-,-,hreg⟩ := hF
  refine ⟨max g₀ t₀,?_⟩
  intro j g hg hbg v D axis hD P P' hP q q'
  obtain ⟨hgw,T,Z,hT1,hT2,hfam⟩ := geom v.w (hreg j).1 g ((le_max_left _ _).trans hg) D axis hD
    (P ∪ P') hP
  obtain ⟨i,hi,h⟩ := entropy j g T 4 ((le_max_right _ _).trans hg) hgw hT1 (by norm_num) P P'
    _ axis _ Z hfam q q'
  refine ⟨g+i,by omega,by omega,?_⟩
  have e : cutSet D axis (g+i) b =
      stripSites (fun σ => (D σ).slice (axis σ) (g+i) b) ∅ := by
    simp only [cutSet,stripSites,Finset.empty_union]
  rw [e]; exact h

/-- l.gap.cut for two rings. -/
theorem assembleGapRingEntropy (entropy : GapStripEntropy.Stmt) (geom : GapRingFamily.Stmt) :
    GapRingEntropy.Stmt := by
  intro X _ _ F hF hsel b hb A hA ε hε
  obtain ⟨Λ,hΛ,geom⟩ := geom A hA
  obtain ⟨K,t₀,hK,entropy⟩ := entropy X F hF hsel b Λ hb hΛ ε hε
  obtain ⟨r₀,geom⟩ := geom b K hb hK
  obtain ⟨C,c,-,-,hreg⟩ := hF
  refine ⟨max r₀ t₀,?_⟩
  intro j r hr hr1 v D hD hw hl P P' hP q q'
  obtain ⟨T,s,t,Z,hT,hrad,hfam⟩ := geom v.w (hreg j).1 r ((le_max_left _ _).trans hr) D hD hw hl
    (P ∪ P') hP
  obtain ⟨i,hi,h⟩ := entropy j r T 8 ((le_max_right _ _).trans hr)
    (by change r ≤ v.w; omega) hT le_rfl P P'
    _ ringAxis _ Z hfam q q'
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩ := hrad i hi
  refine ⟨s+i,t+i,a1,a2,a3,a4,a5,a6,a7,?_⟩
  rw [a8] at h; exact h

end SigmaModel
