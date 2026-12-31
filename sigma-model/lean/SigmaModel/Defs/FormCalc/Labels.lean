module

public import SigmaModel.Defs.FormCalc.Laws

/-!
# u.s1213.mixed, e.cost.ims: blocks between site labels

(Paper, L4829–L4834, L5456–L5467, L5729–L5740.)

* `hessBlock U V x y` is the pairing of the components with first label `x` with those with first
  label `y` through the second derivative `∂_x ∂_y U` of the energy.
* `cutoffError β c w Φ V` is the error of a cutoff `Φ` of the site labels, a sum over the bonds:
  `½ ∑_{x,y} β c_{xy} w_x w_y ∑_{z} (Φ_{xz} - Φ_{yz})² ∫ V_{xz}·V_{yz}` over ordered pairs `x, y`,
  where `z` stands for the other labels.
* `pullArr g` is the pullback of an array by matrices `g_x` at the sites.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.FormCalc

variable {ι : Type*} [Fintype ι] {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {p : ℕ}

open Classical in
/-- The speed one at `x` and zero elsewhere: `d_w` is then the part `d_x` of `d`. -/
noncomputable def siteSpeed {ι : Type*} (x y : ι) : ℝ := if y = x then 1 else 0

/-- The block `∑_{i,j} ⟨V_{xi}, (∂_{xi} ∂_{yj} U) V_{yj}⟩` between two labels. The factor `p + 1`
turns the norm of a `(p+1)`-form into that of the `p`-forms `V_{xi}`. -/
noncomputable def hessBlock {ν : Measure (Config ι n)} (U : (ι → Amb n) → ℝ)
    (V : FormSp 𝕜 ν (p + 1)) (x y : ι) : 𝕜 :=
  ((p + 1 : ℕ) : 𝕜) * ∫ q, ∑ i : Fin n, ∑ j : Fin n, ∑ I : Idx ι n p, (starRingEnd 𝕜)
    ((V : Config ι n → Arr 𝕜 ι n (p + 1)) q (Fin.cons (x, i) I)) *
      ((fderiv ℝ (fderiv ℝ U) (ambient q) (frame q (x, i)) (frame q (y, j)) : ℝ) : 𝕜) *
      (V : Config ι n → Arr 𝕜 ι n (p + 1)) q (Fin.cons (y, j) I) ∂ν

/-- The difference of a cutoff when the first label moves from `x` to `y`. -/
def cutoffDiff (Φ : (Fin (p + 1) → ι) → ℝ) (x y : ι) (l : Fin p → ι) : ℝ :=
  Φ (Fin.cons x l) - Φ (Fin.cons y l)

/-- The localisation error over the bonds of a pair potential. -/
noncomputable def cutoffError {ν : Measure (Config ι n)} (β : ℝ) (c : ι → ι → ℝ) (w : ι → ℝ)
    (Φ : (Fin (p + 1) → ι) → ℝ) (V : FormSp 𝕜 ν (p + 1)) : ℝ :=
  (p + 1 : ℕ) / 2 * ∑ x, ∑ y, β * c x y * w x * w y *
    ∫ q, ∑ i : Fin n, ∑ I : Idx ι n p, cutoffDiff Φ x y (labels I) ^ 2 *
      RCLike.re ((starRingEnd 𝕜) ((V : Config ι n → Arr 𝕜 ι n (p + 1)) q (Fin.cons (x, i) I)) *
        (V : Config ι n → Arr 𝕜 ι n (p + 1)) q (Fin.cons (y, i) I)) ∂ν

/-- Pullback of an array by a matrix at each site: `(g*V)_{xi} = ∑_j (g_x)_{ji} V_{xj}` in each
index. -/
noncomputable def pullArr (g : ι → Matrix (Fin n) (Fin n) ℝ) (v : Arr 𝕜 ι n p) : Arr 𝕜 ι n p :=
  WithLp.toLp 2 fun I => ∑ J : Fin p → Fin n,
    ((∏ k, g (I k).1 (J k) (I k).2 : ℝ) : 𝕜) * v fun k => ((I k).1, J k)

end SigmaModel.FormCalc
