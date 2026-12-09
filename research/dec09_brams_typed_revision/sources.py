from itertools import product
BASE='https://brams.aeronomie.be/downloader.php'
def sources():
    for d,s in product((16,17),('BEGENT','BEHASS')):
        yield d,s,f'{BASE}?type=wav&system={s}_SYS001&year=2026&month=08&day={d}&hours=02&minutes=10'
