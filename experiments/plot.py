"""Plot the comparison counts saved by reproduce.py --full."""
from pathlib import Path
import csv
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

root=Path(__file__).resolve().parent
with (root/'comparisons.csv').open() as f:
    rows=list(csv.DictReader(f))
def col(name):
    return np.array([float(r[name]) for r in rows])
x=np.log2(col('n'))
plt.rcParams.update({'font.size':9.5,'font.family':'DejaVu Sans','pdf.fonttype':42})
fig,ax=plt.subplots(figsize=(6.3,1.90))
fig.subplots_adjust(left=.07,right=.98,bottom=.23,top=.80)
ax.set_axisbelow(True)
ax.set_xlim(7.85,24)
ax.set_ylim(0,10.6)
ax.set_xticks(x,[r'$2^{%d}$'%t for t in x])
ax.set_yticks([0,3,6,9])
ax.grid(axis='y',color='#d5dcdf',linewidth=.55)
ax.spines[:].set_visible(False)
ax.tick_params(axis='both',which='both',length=0,color='#324b5a',labelcolor='#324b5a',pad=4)
for label,name,color,symbol in [('Swapped','swapped_per_key','#a64418','o'),('Original','block_per_key','#165875','s')]:
    y=col(name)
    ax.plot(x,y,marker=symbol,markersize=4,linewidth=1.6,color=color)
    ax.text(x[-1]+.48,y[-1],label,va='center',color=color,weight='bold',size=9)
fig.text(.065,.91,'Mean comparisons per element',weight='bold',color='#233943',va='center',size=9.7)
fig.text(.98,.91,'128 paired samples per size',ha='right',color='#43555d',va='center',size=8.4)
ax.text(20.5,0,'Array size',va='center',ha='left',color='#324b5a',size=8.5)
out = root.parent / ".lake" / "figures"
out.mkdir(parents=True, exist_ok=True)
fig.savefig(out / "blocks.pdf")
