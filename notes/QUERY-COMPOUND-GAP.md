# A finite minimax gap even among iid adversaries

A one-copy raw word is two bits (a,b). Its required label is N on equal words and a on unequal words. Take two independent words with the same arbitrary law, and permit one probe of any individual bit in either word. The output must specify both labels. In this experiment,

    sup over iid laws p (inf over capped randomized algorithms A of Prₚ[A errs]) = 7/9,
    inf over capped randomized algorithms A (sup over iid laws p of Prₚ[A errs]) = 4/5.

The second value is also the worst-input minimax failure. The finite gap 1/45 refers to the order of the algorithm and prior within the iid game. The two-copy example does not give a separation at a fixed asymptotic budget rate.

## Separately known priors

Write s for the probability of equality of a raw word. On a probed row, query a and predict either N always or the exception a always. The better choice has success at least max(s,1−s). On the other independent row, a constant label has success at least max(s,(1−s)/2). Multiplying gives success at least 2/9: on [0,1/3] the bound is (1−s)²/2, on [1/3,1/2] it is s(1−s), and on [1/2,1] it is s². At s=1/3 let the two equal words have respective masses 1/6 and the two unequal words have masses 1/3. Given the probed bit in either row, the largest label probability in that row is 2/3. All three labels on the other row have probability 1/3. A leaf may make an arbitrary joint guess. Independence still forces its conditional success to be at most 2/9.

## A single policy across priors

Choose with probability 1/5 the iid source in which each raw word is uniform on the two unequal words. With probability 4/5 choose the iid source in which each word is uniform on all four words. Under both components, every permitted one-bit observation is a fair bit. Hence observing it does not change the mixing probabilities. Conditional on it, the two possible correct labels of the probed row are N and the unique exception consistent with that bit (for a probe of b the exception is its complement). Under the first component the probed row is exceptional with certainty, and the unprobed row has two equiprobable exceptional labels. Under the uniform component the probed row's two alternatives have probabilities 1/2,1/2 and the unprobed labels have probabilities 1/2,1/4,1/4. The largest mixed mass of a joint guess is 1/5. For instance, for two specified exceptional labels consistent with the bit it is (1/5)(1/2)+(4/5)(1/2)(1/4)=1/5. Thus for every randomized policy one of the two iid laws gives success at most 1/5. The same argument covers early stopping by adding an ignored bit.

For a matching universal policy, with probability 1/5 guess both labels N. Otherwise choose the probed row fairly, read its first bit and guess that it is exceptional. For the other row guess N with probability 1/2, and the two exceptional labels with probability 1/4 each. On a word with two common rows the first branch gives 1/5, on a mixed word the second gives (4/5)(1/2)(1/2)=1/5, and on two exceptional rows it gives (4/5)(1/4)=1/5. This policy exactly equalizes all sixteen physical input words.

## Formal and priority scope

QueryCompoundProbe realizes all one-probe strategies as physical trees and gives a normal form for every early-stopping depth-at-most-one tree. Its normalized-law lower and fixed-prior upper prove the known case. Its two-prior inequality quantifies over arbitrary weights on the finite policy catalogue; every independent private-tape algorithm induces such weights. The explicit forty-outcome mixture has at least eight successful outcomes for each of the sixteen raw inputs. The finite counts are checked by the Lean kernel. The primary direct-product papers address independent games or discounted success. They do not state either finite quantity above. A quantitative finite obstruction to the proposed exchange is sufficient for the present purpose; no historical priority is claimed for a gap in general compound decision theory. [Lean proofs](../proofs/QueryCompoundProbe.lean) · [General exchange question and source audit](QUERY-EXCHANGE-SCOUT.md) · [Drucker](https://arxiv.org/abs/1005.0644) · [Ben-David and Blais](https://cs.uwaterloo.ca/~eblais/assets/pdf/direct_product_theorems.pdf)

Two fixed singular iid priors also give an exponential difference at a positive physical rate on another predicate. Their common-policy error base is (1−r)^(t−1) at 1≤t<2 although the decoder for each known law has zero error. [Fixed-family reliability](QUERY-COMPOUND-FACES.md)
